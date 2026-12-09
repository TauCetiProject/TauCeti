/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel

/-!
# The congruence level subgroups `Γ₀`, `Γ₁`, `Γ` of the symplectic group

Write a symplectic matrix in `l × l` blocks as `γ = (A B; C D)`. For a ring morphism
`f : R →+* S`, such as reduction `ℤ →+* ℤ/N`, the **congruence level subgroups** of the
symplectic group `TauCeti.GLSymplectic l R` are

* `Γ(f) = {γ : f(γ) = 1}` (`TauCeti.GLSymplectic.Gamma`), the kernel of reduction;
* `Γ₁(f) = {γ : f(A) = 1, f(C) = 0, f(D) = 1}` (`TauCeti.GLSymplectic.Gamma1`);
* `Γ₀(f) = {γ : f(C) = 0}` (`TauCeti.GLSymplectic.Gamma0`).

They are the symplectic members of the similitude level groups `TauCeti.GSp.Gamma`,
`TauCeti.GSp.Gamma1` and `TauCeti.GSp.Gamma0`, from which they inherit `Γ(f) ≤ Γ₁(f) ≤ Γ₀(f)`
and the normality of `Γ(f)`. On symplectic matrices the multiplier condition of the similitude
group `Γ₀` is automatic. For `f = Int.castRingHom (ZMod N)` these are Siegel's `Γ_g(N)`,
`Γ₁^{(g)}(N)` and `Γ₀^{(g)}(N)`. When the target ring is finite, as `ℤ/N` is for `N ≥ 1`, all three
have finite index. For `N = 0`, reduction is the identity of `ℤ`, so `Γ_g(0)` is trivial.

Finally, `-1` lies in `Γ₀(f)` for every `f`, and in `Γ(f)` exactly when `2 = 0` in the target
ring.

## Main definitions

* `TauCeti.GLSymplectic.Gamma`, `TauCeti.GLSymplectic.Gamma1`, `TauCeti.GLSymplectic.Gamma0`:
  the congruence level subgroups of the symplectic group at a ring morphism `f`.

## Main results

* `TauCeti.GLSymplectic.mem_Gamma_iff`, `TauCeti.GLSymplectic.mem_Gamma1_iff`,
  `TauCeti.GLSymplectic.mem_Gamma0_iff`: the congruence conditions.
* `TauCeti.GLSymplectic.Gamma_eq_ker`, `TauCeti.GLSymplectic.Gamma.normal`: `Γ(f)` is the kernel
  of reduction, hence normal.
* `TauCeti.GLSymplectic.Gamma_le_Gamma1`, `TauCeti.GLSymplectic.Gamma1_le_Gamma0`:
  `Γ(f) ≤ Γ₁(f) ≤ Γ₀(f)`.
* `TauCeti.GLSymplectic.mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one`,
  `TauCeti.GLSymplectic.mem_Gamma0_of_coe_eq_neg_one`: the membership of `-1`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular
  Forms* (2008), §§2–3: the groups `Γ_g(N)` and `Γ₀(N)`.
* H. Klingen, *Introductory lectures on Siegel modular forms* (1990), Chapter I, §§1–3.
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

variable {R S : Type*} [CommRing R] [CommRing S]

variable (l) in
/-- The **principal congruence subgroup** `Γ(f)` of the symplectic group: the symplectic matrices
whose reduction along `f` is the identity. For `f = Int.castRingHom (ZMod N)` this is Siegel's
`Γ_g(N)`. -/
def Gamma (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- Membership in `Γ(f)`: the reduction is the identity matrix. -/
@[simp]
theorem mem_Gamma_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma l f ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).map f = 1 := by
  simp [Gamma]

/-- `Γ(f)` is a normal subgroup of the symplectic group. -/
instance Gamma.normal (f : R →+* S) : (Gamma l f).Normal :=
  Subgroup.normal_comap _

/-- `Γ(f)` is the kernel of reduction along `f`. -/
theorem Gamma_eq_ker (f : R →+* S) : Gamma l f = (map l f).ker := by
  ext M
  rw [mem_Gamma_iff, MonoidHom.mem_ker, ← Subtype.coe_inj, Units.ext_iff]
  simp

/-- Over a finite target ring, `Γ(f)` has finite index. -/
instance Gamma.finiteIndex [Finite S] (f : R →+* S) : (Gamma l f).FiniteIndex := by
  rw [Gamma_eq_ker]
  infer_instance

variable [Nonempty l]

variable (l) in
/-- The **congruence subgroup** `Γ₀(f)` of the symplectic group: the symplectic matrices whose
lower-left block vanishes after reduction along `f`. For `f = Int.castRingHom (ZMod N)` this is
Siegel's `Γ₀^{(g)}(N) = {γ : C ≡ 0 mod N}`. -/
noncomputable def Gamma0 (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma0 l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- The multiplier of a symplectic matrix, read as a similitude, is `1`. -/
private theorem multiplier_inclusion (M : GLSymplectic l R) :
    GSp.multiplier l R (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R) M) = 1 :=
  (GSp.mem_GLSymplectic_iff _).1 M.property

/-- Membership in `Γ₀(f)`: the reduction of the lower-left block vanishes. -/
@[simp]
theorem mem_Gamma0_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma0 l f ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 := by
  rw [Gamma0, Subgroup.mem_comap, GSp.mem_Gamma0_iff, multiplier_inclusion]
  simp

variable (l) in
/-- The **congruence subgroup** `Γ₁(f)` of the symplectic group: the symplectic matrices whose
reduction along `f` has the form `(1 ∗; 0 1)`. For `f = Int.castRingHom (ZMod N)` this is
Siegel's `Γ₁^{(g)}(N) = {γ : A ≡ D ≡ 1, C ≡ 0 mod N}`. -/
noncomputable def Gamma1 (f : R →+* S) : Subgroup (GLSymplectic l R) :=
  (GSp.Gamma1 l f).comap (Subgroup.inclusion (GSp.GLSymplectic_le_GSp l R))

/-- Membership in `Γ₁(f)`: the reduction is `(1 ∗; 0 1)`. -/
@[simp]
theorem mem_Gamma1_iff {f : R →+* S} {M : GLSymplectic l R} :
    M ∈ Gamma1 l f ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.map f = 1 ∧
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 ∧
          ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂.map f = 1 := by
  rw [Gamma1, Subgroup.mem_comap, GSp.mem_Gamma1_iff, Subgroup.coe_inclusion]

/-- `Γ(f) ≤ Γ₁(f)`. -/
theorem Gamma_le_Gamma1 (f : R →+* S) : Gamma l f ≤ Gamma1 l f :=
  Subgroup.comap_mono (GSp.Gamma_le_Gamma1 f)

/-- `Γ₁(f) ≤ Γ₀(f)`. -/
theorem Gamma1_le_Gamma0 (f : R →+* S) : Gamma1 l f ≤ Gamma0 l f :=
  Subgroup.comap_mono (GSp.Gamma1_le_Gamma0 f)

/-- Over a finite target ring, `Γ₁(f)` has finite index. -/
instance Gamma1.finiteIndex [Finite S] (f : R →+* S) : (Gamma1 l f).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 f)

/-- Over a finite target ring, `Γ₀(f)` has finite index. -/
instance Gamma0.finiteIndex [Finite S] (f : R →+* S) : (Gamma0 l f).FiniteIndex :=
  Subgroup.finiteIndex_of_le ((Gamma_le_Gamma1 f).trans (Gamma1_le_Gamma0 f))

/-- `-1` lies in `Γ(f)` exactly when `2 = 0` in the target ring. -/
theorem mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one {f : R →+* S} {M : GLSymplectic l R}
    (hM : (M : GL (l ⊕ l) R) = -1) : M ∈ Gamma l f ↔ (2 : S) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty l›
  rw [mem_Gamma_iff, hM, ← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
  refine ⟨fun h ↦ by simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inl i), fun h ↦ ?_⟩
  ext a b
  rcases eq_or_ne a b with rfl | hab <;> simp [*]

/-- `-1` lies in `Γ₀(f)` for every `f`. -/
theorem mem_Gamma0_of_coe_eq_neg_one {f : R →+* S} {M : GLSymplectic l R}
    (hM : (M : GL (l ⊕ l) R) = -1) : M ∈ Gamma0 l f := by
  rw [mem_Gamma0_iff, hM, Units.val_neg, Units.val_one]
  ext i j
  simp [toBlocks₂₁]

end GLSymplectic

end TauCeti
