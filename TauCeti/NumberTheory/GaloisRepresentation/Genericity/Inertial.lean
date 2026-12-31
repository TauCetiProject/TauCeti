/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases

/-!
# Generic inertial shapes in dimension two

For a local Galois group `G` with inertia subgroup `I`, the two generic semisimple shapes
of Breuil, Herzig, Hu, Morra and Schraen are specified up to a character twist of *G*.
We take the two fundamental characters of inertia as inputs, in the convention of
Buzzard, Diamond and Jarvis. This separates the representation theory from the
construction of the characters by local reciprocity.

The key point of duality is that the product of the two eigencharacters extends to
the whole group via the determinant. Thus we can exchange the two lines and absorb
the inversion of the characters into the twist, leaving the exponent tuple unchanged.
This gives `Representation.IsBHHMSGeneric.dual` for use with the dual residual
representation in fixed-determinant deformation problems. The exponent bounds also
imply the weaker EGS conditions and, for characters of the prescribed orders,
ramification at the distinguished place.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, arXiv:2009.03127v7, §§1.2 and 8.1 (i).
* M. Emerton, T. Gee and D. Savitt, *Lattices in the cohomology of Shimura curves*,
  arXiv:1305.1594v3, Definition 2.1.1.
-/

public section

open Module

namespace Representation

section

variable {G k V : Type*} [Group G] [CommSemiring k] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {α β : I →* kˣ}

/-- After a common twist by a character of the ambient group, the two characters
`α` and `β` describe the restriction of `ρ` to inertia in a single basis. -/
def HasInertialPair (ρ : Representation k G V) (I : Subgroup G) (α β : I →* kˣ) : Prop :=
  ∃ (χ : G →* kˣ) (e : Basis (Fin 2) k V), ∀ g : I,
    ρ g (e 0) = (↑(χ g * α g) : k) • e 0 ∧ ρ g (e 1) = (↑(χ g * β g) : k) • e 1

theorem hasInertialPair_iff :
    ρ.HasInertialPair I α β ↔
      ∃ (χ : G →* kˣ) (e : Basis (Fin 2) k V), ∀ g : I,
        ρ g (e 0) = (↑(χ g * α g) : k) • e 0 ∧ ρ g (e 1) = (↑(χ g * β g) : k) • e 1 :=
  Iff.rfl

/-- The order of the two characters does not matter. -/
theorem HasInertialPair.symm (h : ρ.HasInertialPair I α β) : ρ.HasInertialPair I β α := by
  obtain ⟨χ, e, he⟩ := h
  exact ⟨χ, e.reindex (Equiv.swap 0 1), fun g ↦ by
    simpa [Basis.reindex_apply] using (he g).symm⟩

/-- Twisting by a character preserves the pair up to twist. -/
theorem HasInertialPair.charTwist (h : ρ.HasInertialPair I α β) (ψ : G →* kˣ) :
    (charTwist ψ ρ).HasInertialPair I α β := by
  obtain ⟨χ, e, he⟩ := h
  refine ⟨ψ * χ, e, fun g ↦ ?_⟩
  simp [(he g).1, (he g).2, mul_smul]

@[simp]
theorem hasInertialPair_charTwist_iff (ψ : G →* kˣ) :
    (charTwist ψ ρ).HasInertialPair I α β ↔ ρ.HasInertialPair I α β := by
  exact ⟨fun h ↦ by simpa using h.charTwist ψ⁻¹, fun h ↦ h.charTwist ψ⟩

/-- Duality inverts the characters on the two lines of the dual basis. -/
theorem HasInertialPair.dual_inv (h : ρ.HasInertialPair I α β) :
    ρ.dual.HasInertialPair I α⁻¹ β⁻¹ := by
  obtain ⟨χ, e, he⟩ := h
  refine ⟨χ⁻¹, e.dualBasis, fun g ↦ ?_⟩
  have hg := he g⁻¹
  simp only [Subgroup.coe_inv, map_inv] at hg
  constructor <;> apply e.ext <;> intro i <;> fin_cases i <;>
    rw [dual_apply_apply] <;> simp [hg.1, hg.2]

/-- A representation with an inertial pair is finite over its coefficient ring. -/
theorem HasInertialPair.finite (h : ρ.HasInertialPair I α β) : Module.Finite k V := by
  obtain ⟨_, e, _⟩ := h
  exact Module.Finite.of_basis e

/-- Distinct eigencharacters force ramification, regardless of the common twist. -/
theorem HasInertialPair.not_le_ker (h : ρ.HasInertialPair I α β) (hne : α ≠ β) :
    ¬ I ≤ ρ.ker := by
  obtain ⟨χ, e, he⟩ := h
  intro hI
  apply hne
  refine MonoidHom.ext fun g ↦ mul_left_cancel (a := χ g) (Units.ext ?_)
  have hg : ρ g = 1 := MonoidHom.mem_ker.mp (hI g.property)
  trans (1 : k)
  · apply e.linearIndependent.smul_left_injective 0
    simpa only [hg, one_apply_eq_self, one_smul] using (he g).1.symm
  · apply e.linearIndependent.smul_left_injective 1
    simpa only [hg, one_apply_eq_self, one_smul] using (he g).2

end

variable {G k V : Type*} [Group G] [CommRing k] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {α β : I →* kˣ}

/-- The product of the two characters extends from inertia to the whole group. -/
theorem HasInertialPair.exists_extend_mul (h : ρ.HasInertialPair I α β) :
    ∃ ψ : G →* kˣ, ψ.comp I.subtype = α * β := by
  obtain ⟨χ, e, he⟩ := h
  refine ⟨ρ.detChar / χ ^ 2, MonoidHom.ext fun g ↦ ?_⟩
  have hd : ρ.detChar g = (χ g * α g) * (χ g * β g) := by
    apply Units.ext
    rw [coe_detChar_apply, ← LinearMap.det_toMatrix e, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, (he g).1, (he g).2]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, div_apply,
    pow_apply, mul_apply, hd]
  rw [mul_mul_mul_comm, ← sq, mul_div_cancel_left]

/-- Simultaneous inversion of the two characters preserves the pair up to twist. -/
theorem HasInertialPair.inv (h : ρ.HasInertialPair I α β) :
    ρ.HasInertialPair I α⁻¹ β⁻¹ := by
  obtain ⟨ψ, hψ⟩ := h.exists_extend_mul
  obtain ⟨χ, e, he⟩ := h.symm
  refine ⟨χ * ψ, e, fun g ↦ ?_⟩
  have hg : ψ g = α g * β g := DFunLike.congr_fun hψ g
  simp only [mul_apply, inv_apply, hg, (he g).1, (he g).2]
  rw [mul_assoc (χ _), mul_inv_cancel_comm, mul_assoc (χ _), mul_inv_cancel_right]
  exact ⟨rfl, rfl⟩

/-- In dimension two the contragredient has the very same pair up to twist. -/
theorem HasInertialPair.dual (h : ρ.HasInertialPair I α β) :
    ρ.dual.HasInertialPair I α β := by
  simpa only [inv_inv α, inv_inv β] using h.dual_inv.inv

end Representation

namespace Nat

variable {p f : ℕ} {r : Fin f → ℕ}

/-- The exponent of the first fundamental character in the two semisimple recipes.
The zeroth coordinate gives the units digit. -/
def inertialExponent (p : ℕ) {f : ℕ} (r : Fin f → ℕ) : ℕ :=
  ∑ i : Fin f, (r i + 1) * p ^ (i : ℕ)

theorem inertialExponent_def :
    inertialExponent p r = ∑ i : Fin f, (r i + 1) * p ^ (i : ℕ) := (rfl)

@[simp]
theorem inertialExponent_one (p : ℕ) (r : Fin 1 → ℕ) :
    inertialExponent p r = r 0 + 1 := by
  simp [inertialExponent_def]

/-- The exponent fits in `f` base-`p` digits when each digit is less than `p`. -/
theorem inertialExponent_lt_pow (hr : ∀ i, r i + 1 < p) :
    inertialExponent p r < p ^ f := by
  simpa only [inertialExponent_def, finFunctionFinEquiv_apply] using
    (finFunctionFinEquiv (fun i ↦ ⟨r i + 1, hr i⟩ : Fin f → Fin p)).isLt

/-- The reducible exponent bounds of Emerton–Gee–Savitt. Both constant endpoint
tuples are excluded. -/
def EGSReducibleBounds (p : ℕ) {f : ℕ} (r : Fin f → ℕ) : Prop :=
  (∀ i, r i + 3 ≤ p) ∧ (∃ i, r i ≠ 0) ∧ (∃ i, r i ≠ p - 3)

theorem egsReducibleBounds_iff :
    EGSReducibleBounds p r ↔
      (∀ i, r i + 3 ≤ p) ∧ (∃ i, r i ≠ 0) ∧ (∃ i, r i ≠ p - 3) :=
  Iff.rfl

/-- The reducible exponent bounds at the distinguished place. -/
def BHHMSReducibleBounds (p : ℕ) {f : ℕ} (r : Fin f → ℕ) : Prop :=
  0 < f ∧ ∀ i, 12 ≤ r i ∧ r i ≤ p - 15

theorem bhhmsReducibleBounds_iff :
    BHHMSReducibleBounds p r ↔ 0 < f ∧ ∀ i, 12 ≤ r i ∧ r i ≤ p - 15 :=
  Iff.rfl

/-- The stronger reducible bounds exclude both exceptional EGS tuples. -/
theorem BHHMSReducibleBounds.egs (h : BHHMSReducibleBounds p r) : EGSReducibleBounds p r := by
  have : NeZero f := ⟨h.1.ne'⟩
  have := h.2 0
  exact ⟨fun i ↦ by have := h.2 i; omega, ⟨0, by omega⟩, ⟨0, by omega⟩⟩

variable [NeZero f]

/-- The irreducible exponent bounds of Emerton–Gee–Savitt. The first digit
has both endpoints shifted up by one. -/
def EGSIrreducibleBounds (p : ℕ) {f : ℕ} [NeZero f] (r : Fin f → ℕ) : Prop :=
  (1 ≤ r 0 ∧ r 0 + 2 ≤ p) ∧ ∀ i ≠ 0, r i + 3 ≤ p

theorem egsIrreducibleBounds_iff :
    EGSIrreducibleBounds p r ↔ (1 ≤ r 0 ∧ r 0 + 2 ≤ p) ∧ ∀ i ≠ 0, r i + 3 ≤ p :=
  Iff.rfl

/-- The irreducible exponent bounds at the distinguished place, with the
exceptional interval at index zero only. -/
def BHHMSIrreducibleBounds (p : ℕ) {f : ℕ} [NeZero f] (r : Fin f → ℕ) : Prop :=
  (13 ≤ r 0 ∧ r 0 ≤ p - 14) ∧ ∀ i ≠ 0, 12 ≤ r i ∧ r i ≤ p - 15

theorem bhhmsIrreducibleBounds_iff :
    BHHMSIrreducibleBounds p r ↔
      (13 ≤ r 0 ∧ r 0 ≤ p - 14) ∧ ∀ i ≠ 0, 12 ≤ r i ∧ r i ≤ p - 15 :=
  Iff.rfl

/-! In residue degree one the EGS exclusions in the reducible case make both
inequalities strict. The irreducible case has only the exceptional coordinate. -/

@[simp]
theorem egsReducibleBounds_one_iff (r : Fin 1 → ℕ) :
    EGSReducibleBounds p r ↔ 0 < r 0 ∧ r 0 < p - 3 := by
  simp only [egsReducibleBounds_iff, Fin.forall_fin_one, Fin.exists_fin_one]
  omega

@[simp]
theorem egsIrreducibleBounds_one_iff (r : Fin 1 → ℕ) :
    EGSIrreducibleBounds p r ↔ 1 ≤ r 0 ∧ r 0 ≤ p - 2 := by
  simp [egsIrreducibleBounds_iff, Fin.forall_fin_one]
  omega

@[simp]
theorem bhhmsReducibleBounds_one_iff (r : Fin 1 → ℕ) :
    BHHMSReducibleBounds p r ↔ 12 ≤ r 0 ∧ r 0 ≤ p - 15 := by
  simp [bhhmsReducibleBounds_iff, Fin.forall_fin_one]

@[simp]
theorem bhhmsIrreducibleBounds_one_iff (r : Fin 1 → ℕ) :
    BHHMSIrreducibleBounds p r ↔ 13 ≤ r 0 ∧ r 0 ≤ p - 14 := by
  simp [bhhmsIrreducibleBounds_iff, Fin.forall_fin_one]

/-- The stronger irreducible bounds imply the EGS bounds at every index. -/
theorem BHHMSIrreducibleBounds.egs (h : BHHMSIrreducibleBounds p r) :
    EGSIrreducibleBounds p r :=
  ⟨by have := h.1; omega, fun i hi ↦ by have := h.2 i hi; omega⟩

/-- Either exponent box forces the prime to be at least 29. -/
theorem Prime.twentyNine_le_of_bhhmsBounds (hp : p.Prime)
    (h : BHHMSReducibleBounds p r ∨ BHHMSIrreducibleBounds p r) : 29 ≤ p := by
  have h27 : 27 ≤ p := by
    rcases h with h | h
    · have := h.2 0
      omega
    · have := h.1
      omega
  have : p ≠ 27 := by rintro rfl; exact (by decide : ¬ Nat.Prime 27) hp
  have : p ≠ 28 := by rintro rfl; exact (by decide : ¬ Nat.Prime 28) hp
  omega

/-- The inertial exponent is positive in positive residue degree. -/
theorem inertialExponent_pos (p : ℕ) {f : ℕ} [NeZero f] (r : Fin f → ℕ) :
    0 < inertialExponent p r := by
  rw [inertialExponent_def]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ _, by simp⟩

/-- With all digits at most `p - 2` the exponent lies strictly below the order
of the niveau `f` fundamental character. -/
theorem inertialExponent_lt_pow_sub_one (hr : ∀ i, r i + 3 ≤ p) :
    inertialExponent p r < p ^ f - 1 := by
  have hp : 1 ≤ p := by have := hr 0; omega
  rw [inertialExponent_def, ← geom_sum_mul_of_one_le hp, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  rw [mul_comm (r i + 1)]
  exact Nat.mul_lt_mul_of_pos_left (by have := hr i; omega) (pow_pos hp _)

/-- At niveau `2f` the first digit may be `p - 1`, but the exponent is
still smaller than `p ^ f`. -/
theorem EGSIrreducibleBounds.inertialExponent_lt_pow (h : EGSIrreducibleBounds p r) :
    inertialExponent p r < p ^ f := by
  apply Nat.inertialExponent_lt_pow
  intro i
  by_cases hi : i = 0
  · subst i
    exact h.1.2
  · have := h.2 i hi
    omega

end Nat

namespace Representation

open Nat

section

variable {G k V : Type*} [Group G] [CommSemiring k] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {ω ω' : I →* kˣ}
  {p f : ℕ} [NeZero f]

/-- The two semisimple inertial shapes of Emerton–Gee–Savitt, expressed using
their fundamental characters (the inverses of the BDJ characters). This only
specifies inertia, without the nonsplit extension case of EGS genericity. -/
def HasEGSInertialPair (ρ : Representation k G V) (I : Subgroup G) (p f : ℕ) [NeZero f]
    (ω ω' : I →* kˣ) : Prop :=
  ∃ r : Fin f → ℕ,
    (EGSReducibleBounds p r ∧ ρ.HasInertialPair I (ω ^ inertialExponent p r) 1) ∨
    (EGSIrreducibleBounds p r ∧ ρ.HasInertialPair I (ω' ^ inertialExponent p r)
      (ω' ^ (p ^ f * inertialExponent p r)))

theorem hasEGSInertialPair_iff :
    ρ.HasEGSInertialPair I p f ω ω' ↔ ∃ r : Fin f → ℕ,
      (EGSReducibleBounds p r ∧ ρ.HasInertialPair I (ω ^ inertialExponent p r) 1) ∨
      (EGSIrreducibleBounds p r ∧ ρ.HasInertialPair I (ω' ^ inertialExponent p r)
        (ω' ^ (p ^ f * inertialExponent p r))) :=
  Iff.rfl

/-- For fundamental characters of the prescribed orders, EGS generic inertia
is nontrivial in both semisimple cases. -/
theorem HasEGSInertialPair.not_le_ker (h : ρ.HasEGSInertialPair I p f ω ω')
    (hω : orderOf ω = p ^ f - 1) (hω' : orderOf ω' = p ^ (2 * f) - 1) :
    ¬ I ≤ ρ.ker := by
  obtain ⟨r, ⟨hr, hi⟩ | ⟨hr, hi⟩⟩ := h
  · apply hi.not_le_ker
    intro he
    have := orderOf_le_of_pow_eq_one (x := ω) (inertialExponent_pos p r) he
    exact (inertialExponent_lt_pow_sub_one hr.1).not_ge (hω ▸ this)
  · apply hi.not_le_ker
    have hpos := inertialExponent_pos p r
    have hlt := hr.inertialExponent_lt_pow
    have hq : 1 < p ^ f := by omega
    have h₁ : inertialExponent p r < p ^ f * inertialExponent p r :=
      lt_mul_of_one_lt_left hpos hq
    have h₂ : p ^ f * inertialExponent p r < orderOf ω' := by
      rw [hω', two_mul, pow_add]
      have := Nat.mul_le_mul_left (p ^ f) hlt
      rw [Nat.mul_succ] at this
      omega
    exact fun he ↦ h₁.ne (pow_injOn_Iio_orderOf (h₁.trans h₂) h₂ he)

@[simp]
theorem hasEGSInertialPair_charTwist_iff (χ : G →* kˣ) :
    (charTwist χ ρ).HasEGSInertialPair I p f ω ω' ↔ ρ.HasEGSInertialPair I p f ω ω' := by
  simp [hasEGSInertialPair_iff]

end

section

variable {G k V : Type*} [Group G] [CommRing k] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {ω ω' : I →* kˣ}
  {p f : ℕ} [NeZero f]

/-- Duality preserves the EGS inertial condition for the given fundamental characters. -/
theorem HasEGSInertialPair.dual (h : ρ.HasEGSInertialPair I p f ω ω') :
    ρ.dual.HasEGSInertialPair I p f ω ω' := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.imp (And.imp_right HasInertialPair.dual) (And.imp_right HasInertialPair.dual)⟩

end

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {I : Subgroup G} {ω ω' : I →* kˣ}
  {p f : ℕ} [NeZero f]

/-- The semisimple genericity condition at the distinguished place of
Breuil–Herzig–Hu–Morra–Schraen. Supply the fundamental characters `ω` of niveau
`f` and `ω'` of niveau `2f`, both in the BDJ convention. -/
def IsBHHMSGeneric (ρ : Representation k G V) (I : Subgroup G) (p f : ℕ) [NeZero f]
    (ω ω' : I →* kˣ) : Prop :=
  ρ.IsSemisimpleRepresentation ∧ ∃ r : Fin f → ℕ,
    (BHHMSReducibleBounds p r ∧ ρ.HasInertialPair I (ω ^ inertialExponent p r) 1) ∨
    (BHHMSIrreducibleBounds p r ∧ ρ.HasInertialPair I (ω' ^ inertialExponent p r)
      (ω' ^ (p ^ f * inertialExponent p r)))

theorem isBHHMSGeneric_iff :
    ρ.IsBHHMSGeneric I p f ω ω' ↔ ρ.IsSemisimpleRepresentation ∧ ∃ r : Fin f → ℕ,
      (BHHMSReducibleBounds p r ∧ ρ.HasInertialPair I (ω ^ inertialExponent p r) 1) ∨
      (BHHMSIrreducibleBounds p r ∧ ρ.HasInertialPair I (ω' ^ inertialExponent p r)
        (ω' ^ (p ^ f * inertialExponent p r))) :=
  Iff.rfl

/-- The prime bound is a consequence of genericity, even in degree one. -/
theorem IsBHHMSGeneric.twentyNine_le (h : ρ.IsBHHMSGeneric I p f ω ω') (hp : p.Prime) :
    29 ≤ p := by
  obtain ⟨r, hr⟩ := h.2
  exact hp.twentyNine_le_of_bhhmsBounds (hr.imp And.left And.left)

/-- Genericity gives the EGS pair in the inverse fundamental character convention. -/
theorem IsBHHMSGeneric.hasEGSInertialPair (h : ρ.IsBHHMSGeneric I p f ω ω') :
    ρ.HasEGSInertialPair I p f ω⁻¹ ω'⁻¹ := by
  obtain ⟨r, hr⟩ := h.2
  refine ⟨r, ?_⟩
  rcases hr with ⟨hb, hi⟩ | ⟨hb, hi⟩
  · exact Or.inl ⟨hb.egs, by simpa only [inv_pow ω, inv_one (G := I →* kˣ)] using hi.inv⟩
  · exact Or.inr ⟨hb.egs, by simpa only [inv_pow ω'] using hi.inv⟩

@[simp]
theorem isBHHMSGeneric_charTwist_iff (χ : G →* kˣ) :
    (charTwist χ ρ).IsBHHMSGeneric I p f ω ω' ↔ ρ.IsBHHMSGeneric I p f ω ω' := by
  simp [isBHHMSGeneric_iff]

/-- Duality preserves semisimplicity and genericity (Breuil–Herzig–Hu–Morra–Schraen,
§8.1 (i)). For preservation of a fixed inertial pair, see `HasInertialPair.dual`. -/
theorem IsBHHMSGeneric.dual (h : ρ.IsBHHMSGeneric I p f ω ω') :
    ρ.dual.IsBHHMSGeneric I p f ω ω' := by
  obtain ⟨hs, r, hr⟩ := h
  have : Module.Finite k V := hr.elim (fun h ↦ h.2.finite) (fun h ↦ h.2.finite)
  exact ⟨inferInstance, r, hr.imp (And.imp_right HasInertialPair.dual)
    (And.imp_right HasInertialPair.dual)⟩

/-- The distinguished place belongs to the ramification set. -/
theorem IsBHHMSGeneric.not_le_ker (h : ρ.IsBHHMSGeneric I p f ω ω')
    (hω : orderOf ω = p ^ f - 1) (hω' : orderOf ω' = p ^ (2 * f) - 1) :
    ¬ I ≤ ρ.ker :=
  h.hasEGSInertialPair.not_le_ker ((orderOf_inv ω).trans hω) ((orderOf_inv ω').trans hω')

end Representation
