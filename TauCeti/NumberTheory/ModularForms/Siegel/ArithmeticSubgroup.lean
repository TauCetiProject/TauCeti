/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import Mathlib.GroupTheory.Commensurable
import TauCeti.Data.Matrix.Block

/-!
# Congruence subgroups and arithmetic subgroups of the real symplectic group

Siegel modular forms of degree `g` are automorphic under subgroups of the real symplectic group
`Sp_{2g}(ℝ)` (`TauCeti.GLSymplectic (Fin g) ℝ`) that are commensurable with the **Siegel modular
group** `Γ_g`, the image of `Sp_{2g}(ℤ)`. This file sets up these groups, generalising Mathlib's
degree-one theory of `Subgroup.IsArithmetic` from `GL(2, ℝ)` to the symplectic group of an
arbitrary finite index type `l`.

Over the integers, write a symplectic matrix in `l × l` blocks as `γ = (A B; C D)`. For a ring
morphism `f : R →+* S`, such as reduction `ℤ →+* ℤ/N`, the **congruence level subgroups** of the
symplectic group are

* `Γ(f) = {γ : f(γ) = 1}` (`TauCeti.GLSymplectic.Gamma`), the kernel of reduction;
* `Γ₁(f) = {γ : f(A) = 1, f(C) = 0, f(D) = 1}` (`TauCeti.GLSymplectic.Gamma1`);
* `Γ₀(f) = {γ : f(C) = 0}` (`TauCeti.GLSymplectic.Gamma0`).

They are the symplectic members of the similitude level groups `TauCeti.GSp.Gamma`,
`TauCeti.GSp.Gamma1` and `TauCeti.GSp.Gamma0`, from which they inherit `Γ(f) ≤ Γ₁(f) ≤ Γ₀(f)`
and the normality of `Γ(f)`. On symplectic matrices the multiplier condition of the similitude
group `Γ₀` is automatic. For `f = Int.castRingHom (ZMod N)` these are Siegel's `Γ_g(N)`,
`Γ₁^{(g)}(N)` and `Γ₀^{(g)}(N)`. When the target ring is finite, as `ℤ/N` is for `N ≥ 1`, all three
have finite index. For `N = 0`, reduction is the identity of `ℤ`, so `Γ_g(0)` is trivial; this is
why the arithmeticity statements carry `[NeZero N]`.

Over the reals, `TauCeti.GLSymplectic.siegelModularGroup l` is the image `Γ_g` of `Sp_{2g}(ℤ)`
in `Sp_{2g}(ℝ)`, and a subgroup of `Sp_{2g}(ℝ)` is **arithmetic**
(`TauCeti.GLSymplectic.IsArithmetic`) if it is commensurable with `Γ_g`. The image of a subgroup
of `Sp_{2g}(ℤ)` is arithmetic exactly when the subgroup has finite index
(`TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`). Consequently every **congruence
subgroup of level `N`**, a subgroup `Γ` with `Γ_g(N) ≤ Γ ≤ Γ_g` for some `N ≥ 1`, is arithmetic
(`TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`). In particular the images of `Γ_g(N)`,
`Γ₁^{(g)}(N)` and `Γ₀^{(g)}(N)` are arithmetic.

The **translation lattice** `L_Γ` of a subgroup `Γ ≤ Sp_{2g}(ℝ)`
(`TauCeti.GLSymplectic.translationLattice`) is the additive group of the real matrices `S` with
`n(S) = (1 S; 0 1) ∈ Γ`; its elements are symmetric. A function invariant under `Γ` is periodic
under `τ ↦ τ + S` for `S ∈ L_Γ`, so `L_Γ` indexes Fourier expansions. For the Siegel modular
group, `Γ₁(f)` and `Γ₀(f)` it is `Sym_g(ℤ)`, the symmetric integral matrices, while for `Γ_g(N)`
it is `N · Sym_g(ℤ)`.

Finally, `-1` lies in `Γ₀^{(g)}(N)` for every `N`, and in `Γ_g(N)` exactly when `N ∣ 2`, that is,
for `N ≥ 1`, exactly when `N ≤ 2`.

## Main definitions

* `TauCeti.GLSymplectic.Gamma`, `TauCeti.GLSymplectic.Gamma1`, `TauCeti.GLSymplectic.Gamma0`:
  the congruence level subgroups of the symplectic group at a ring morphism `f`.
* `TauCeti.GLSymplectic.siegelModularGroup`: the Siegel modular group `Γ_g ≤ Sp_{2g}(ℝ)`.
* `TauCeti.GLSymplectic.IsArithmetic`: commensurability with `Γ_g`.
* `TauCeti.GLSymplectic.translationLattice`: the translation lattice `L_Γ`.

## Main results

* `TauCeti.GLSymplectic.mem_Gamma_iff`, `TauCeti.GLSymplectic.mem_Gamma1_iff`,
  `TauCeti.GLSymplectic.mem_Gamma0_iff`: the congruence conditions.
* `TauCeti.GLSymplectic.Gamma_le_Gamma1`, `TauCeti.GLSymplectic.Gamma1_le_Gamma0`:
  `Γ(f) ≤ Γ₁(f) ≤ Γ₀(f)`.
* `TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`: images of subgroups of `Sp_{2g}(ℤ)`
  are arithmetic exactly when they have finite index.
* `TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`: congruence subgroups are arithmetic.
* `TauCeti.GLSymplectic.mem_translationLattice_siegelModularGroup_iff`,
  `TauCeti.GLSymplectic.mem_translationLattice_map_Gamma_iff`,
  `TauCeti.GLSymplectic.translationLattice_map_Gamma1`,
  `TauCeti.GLSymplectic.translationLattice_map_Gamma0`: the translation lattices of `Γ_g`,
  `Γ_g(N)`, `Γ₁(f)` and `Γ₀(f)`.
* `TauCeti.GLSymplectic.mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one` and
  `TauCeti.GLSymplectic.mem_map_Gamma0_of_coe_eq_neg_one`: `-1 ∈ Γ_g(N)` exactly when `N ∣ 2`,
  and `-1 ∈ Γ₀^{(g)}(N)` always.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular
  Forms* (2008), §§2–4: the groups `Γ_g`, `Γ_g(N)`, `Γ₀(N)`, arithmetic subgroups and the
  translations `τ ↦ τ + S` behind Fourier expansions.
* H. Klingen, *Introductory lectures on Siegel modular forms* (1990), Chapter I, §§1–3.
* The arithmeticity API follows Mathlib's `Subgroup.IsArithmetic` for `GL(2, ℝ)`, in
  `Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups` (David Loeffler).
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

/-! ### The congruence level subgroups -/

section Level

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

end Level

/-! ### The Siegel modular group and arithmetic subgroups -/

variable (l) in
/-- The **Siegel modular group** `Γ_g`: the image of the integral symplectic group `Sp_{2g}(ℤ)`
in the real symplectic group `Sp_{2g}(ℝ)`. -/
def siegelModularGroup : Subgroup (GLSymplectic l ℝ) :=
  (map l (Int.castRingHom ℝ)).range

/-- The image of every subgroup of `Sp_{2g}(ℤ)` lies in the Siegel modular group. -/
theorem map_le_siegelModularGroup (Γ : Subgroup (GLSymplectic l ℤ)) :
    Γ.map (map l (Int.castRingHom ℝ)) ≤ siegelModularGroup l :=
  Subgroup.map_le_range _ Γ

/-- A subgroup of the real symplectic group is **arithmetic** if it is commensurable with the
Siegel modular group `Γ_g`. This is the analogue of Mathlib's degree-one `Subgroup.IsArithmetic`
for subgroups of `GL(2, ℝ)`. -/
@[mk_iff]
class IsArithmetic (Γ : Subgroup (GLSymplectic l ℝ)) : Prop where
  is_commensurable : Γ.Commensurable (siegelModularGroup l)

/-- The Siegel modular group is arithmetic. -/
instance : IsArithmetic (siegelModularGroup l) :=
  ⟨.refl _⟩

/-- **The image of a subgroup of `Sp_{2g}(ℤ)` is arithmetic exactly when the subgroup has finite
index.** -/
theorem isArithmetic_map_iff_finiteIndex {Γ : Subgroup (GLSymplectic l ℤ)} :
    IsArithmetic (Γ.map (map l (Int.castRingHom ℝ))) ↔ Γ.FiniteIndex := by
  rw [isArithmetic_iff, siegelModularGroup, MonoidHom.range_eq_map,
    Subgroup.Commensurable.map_injective_iff (map_injective Int.cast_injective),
    Subgroup.Commensurable.top_right_iff]

/-- The image of a finite-index subgroup of `Sp_{2g}(ℤ)` is arithmetic. -/
instance (Γ : Subgroup (GLSymplectic l ℤ)) [Γ.FiniteIndex] :
    IsArithmetic (Γ.map (map l (Int.castRingHom ℝ))) :=
  isArithmetic_map_iff_finiteIndex.2 ‹_›

/-- The preimage in `Sp_{2g}(ℤ)` of an arithmetic subgroup has finite index. -/
instance IsArithmetic.finiteIndex_comap (Γ : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ] :
    (Γ.comap (map l (Int.castRingHom ℝ))).FiniteIndex :=
  ⟨Γ.index_comap (map l (Int.castRingHom ℝ)) ▸ IsArithmetic.is_commensurable.1.relIndex_ne_zero⟩

/-- The intersection of two arithmetic subgroups is arithmetic. -/
instance IsArithmetic.inf (Γ Γ' : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ]
    [IsArithmetic Γ'] : IsArithmetic (Γ ⊓ Γ') :=
  ⟨IsArithmetic.is_commensurable.inf_left IsArithmetic.is_commensurable⟩

/-- **Congruence subgroups are arithmetic**: a subgroup `Γ` of `Sp_{2g}(ℝ)` with
`Γ_g(N) ≤ Γ ≤ Γ_g` for some `N ≥ 1` is arithmetic. The bound `Γ ≤ Γ_g` is needed: a subgroup
of `Sp_{2g}(ℝ)` containing `Γ_g(N)` need not be commensurable with `Γ_g`. -/
theorem isArithmetic_of_map_Gamma_le {N : ℕ} [NeZero N] {Γ : Subgroup (GLSymplectic l ℝ)}
    (hN : (Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ)) ≤ Γ)
    (hΓ : Γ ≤ siegelModularGroup l) : IsArithmetic Γ := by
  rw [← Subgroup.map_comap_eq_self hΓ, isArithmetic_map_iff_finiteIndex]
  exact Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 hN)

/-! ### Translation lattices -/

/-- The **translation lattice** `L_Γ` of a subgroup `Γ` of `Sp_{2g}(ℝ)`: the real matrices `S`
whose translation `n(S) = (1 S; 0 1)` lies in `Γ`. Since `n(S) n(T) = n(S + T)`, it is an additive
subgroup. Its elements are symmetric (`TauCeti.GLSymplectic.isSymm_of_mem_translationLattice`);
a form invariant under `Γ` is periodic under `τ ↦ τ + S` for `S ∈ L_Γ`, which indexes its
Fourier expansion. This is the analogue of Mathlib's degree-one `Subgroup.strictPeriods`. -/
def translationLattice (Γ : Subgroup (GLSymplectic l ℝ)) : AddSubgroup (Matrix l l ℝ) where
  carrier := {S | ∃ γ ∈ Γ, ((γ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = fromBlocks 1 S 0 1}
  add_mem' := by
    rintro S T ⟨γ, hγ, hγS⟩ ⟨δ, hδ, hδT⟩
    refine ⟨γ * δ, Γ.mul_mem hγ hδ, ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, hγS, hδT, fromBlocks_multiply]
    simp [add_comm]
  zero_mem' := ⟨1, Γ.one_mem, by simp⟩
  neg_mem' := by
    rintro S ⟨γ, hγ, hγS⟩
    refine ⟨γ⁻¹, Γ.inv_mem hγ, ?_⟩
    rw [Subgroup.coe_inv, Matrix.coe_units_inv, hγS]
    refine Matrix.inv_eq_left_inv ?_
    rw [fromBlocks_multiply]
    simp

/-- Membership in the translation lattice: `n(S) = (1 S; 0 1)` lies in `Γ`. -/
theorem mem_translationLattice_iff {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ} :
    S ∈ translationLattice Γ ↔
      ∃ γ ∈ Γ, ((γ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = fromBlocks 1 S 0 1 :=
  Iff.rfl

/-- The translation lattice is monotone in the group. -/
theorem translationLattice_mono {Γ Γ' : Subgroup (GLSymplectic l ℝ)} (h : Γ ≤ Γ') :
    translationLattice Γ ≤ translationLattice Γ' :=
  fun _ ⟨γ, hγ, hγS⟩ ↦ ⟨γ, h hγ, hγS⟩

/-- The elements of a translation lattice are symmetric: `(1 S; 0 1)` is symplectic only for
symmetric `S`. -/
theorem isSymm_of_mem_translationLattice {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ}
    (hS : S ∈ translationLattice Γ) : S.IsSymm := by
  obtain ⟨γ, -, hγS⟩ := hS
  have h := mem_iff_mem_symplecticGroup.1 γ.property
  rw [hγS, SymplecticGroup.fromBlocks_mem_iff] at h
  exact IsSymm.ext_iff.2 fun i j ↦ by simpa using (congrFun (congrFun h.2.1 j) i).symm

/-- The integral translation `n(T) = (1 T; 0 1)` for a symmetric integral matrix `T`. -/
private def translationInt (T : Matrix l l ℤ) (hT : T.IsSymm) : GLSymplectic l ℤ :=
  ⟨ofSymplecticGroup l ℤ ⟨fromBlocks 1 T 0 1, SymplecticGroup.fromBlocks_upper_mem hT⟩,
    ofSymplecticGroup_mem l ℤ _⟩

/-- The underlying matrix of `n(T)` is `(1 T; 0 1)`. -/
private theorem coe_translationInt (T : Matrix l l ℤ) (hT : T.IsSymm) :
    ((translationInt T hT : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ) = fromBlocks 1 T 0 1 :=
  coe_ofSymplecticGroup l ℤ _

/-- The real image of `n(T)` is `(1 T; 0 1)` with `T` read as a real matrix. -/
private theorem coe_map_translationInt (T : Matrix l l ℤ) (hT : T.IsSymm) :
    ((map l (Int.castRingHom ℝ) (translationInt T hT) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) = fromBlocks 1 (T.map ((↑) : ℤ → ℝ)) 0 1 := by
  rw [coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    coe_translationInt, fromBlocks_map]
  simp

omit [Fintype l] in
/-- An integral matrix whose real image is a translation `(1 S; 0 1)` is the integral
translation by its upper-right block, and that block has real image `S`. -/
private theorem eq_fromBlocks_of_map_eq {M : Matrix (l ⊕ l) (l ⊕ l) ℤ} {S : Matrix l l ℝ}
    (h : M.map ((↑) : ℤ → ℝ) = fromBlocks 1 S 0 1) :
    M = fromBlocks 1 M.toBlocks₁₂ 0 1 ∧ M.toBlocks₁₂.map ((↑) : ℤ → ℝ) = S := by
  have hS : M.toBlocks₁₂.map ((↑) : ℤ → ℝ) = S := by
    rw [← toBlocks₁₂_map, h, toBlocks_fromBlocks₁₂]
  refine ⟨Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective ?_, hS⟩
  beta_reduce
  rw [h, fromBlocks_map, hS]
  simp

/-- The translation lattice of the image of a subgroup `Γ` of `Sp_{2g}(ℤ)` consists of the real
images of the symmetric integral matrices `T` with `n(T) ∈ Γ`. -/
private theorem mem_translationLattice_map_iff {Γ : Subgroup (GLSymplectic l ℤ)}
    {S : Matrix l l ℝ} :
    S ∈ translationLattice (Γ.map (map l (Int.castRingHom ℝ))) ↔
      ∃ (T : Matrix l l ℤ) (hT : T.IsSymm), translationInt T hT ∈ Γ ∧
        T.map ((↑) : ℤ → ℝ) = S := by
  constructor
  · intro hS
    obtain ⟨-, ⟨M, hMΓ, rfl⟩, hM⟩ := id hS
    rw [coe_map, Matrix.GeneralLinearGroup.val_map_apply] at hM
    obtain ⟨hMT, hT⟩ := eq_fromBlocks_of_map_eq hM
    have hTsymm : ((M : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂.IsSymm :=
      (isSymm_map_iff (Int.cast_injective (α := ℝ))).1 (hT ▸ isSymm_of_mem_translationLattice hS)
    have hMeq : translationInt _ hTsymm = M :=
      Subtype.ext <| Units.ext <| (coe_translationInt _ hTsymm).trans hMT.symm
    refine ⟨_, hTsymm, ?_, hT⟩
    rw [hMeq]
    exact hMΓ
  · rintro ⟨T, hT, hTΓ, rfl⟩
    exact ⟨_, ⟨translationInt T hT, hTΓ, rfl⟩, coe_map_translationInt T hT⟩

/-- **The translation lattice of the Siegel modular group** is `Sym_g(ℤ)`: the real images of the
symmetric integral matrices. -/
theorem mem_translationLattice_siegelModularGroup_iff {S : Matrix l l ℝ} :
    S ∈ translationLattice (siegelModularGroup l) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [siegelModularGroup, MonoidHom.range_eq_map, mem_translationLattice_map_iff]
  exact ⟨fun ⟨T, hT, _, hTS⟩ ↦ ⟨T, hT, hTS⟩, fun ⟨T, hT, hTS⟩ ↦ ⟨T, hT, trivial, hTS⟩⟩

/-- **The translation lattice of `Γ_g(N)`** is `N · Sym_g(ℤ)`: the real images of the symmetric
integral matrices all of whose entries are divisible by `N`. -/
theorem mem_translationLattice_map_Gamma_iff {N : ℕ} {S : Matrix l l ℝ} :
    S ∈ translationLattice ((Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ))) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ (∀ i j, (N : ℤ) ∣ T i j) ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [mem_translationLattice_map_iff]
  refine exists_congr fun T ↦ ⟨fun ⟨hT, hTΓ, hTS⟩ ↦ ⟨hT, ?_, hTS⟩, fun ⟨hT, hTN, hTS⟩ ↦
    ⟨hT, ?_, hTS⟩⟩
  · intro i j
    rw [mem_Gamma_iff, coe_translationInt, fromBlocks_map] at hTΓ
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using
      congrFun (congrFun hTΓ (Sum.inl i)) (Sum.inr j)
  · rw [mem_Gamma_iff, coe_translationInt, fromBlocks_map]
    have : (T.map fun x : ℤ ↦ (x : ZMod N)) = 0 := by
      ext i j
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hTN i j
    simp [this]

/-- **The translation lattice of `Γ₁(f)`** is `Sym_g(ℤ)` for every `f`: integral translations have
`A = D = 1` and `C = 0`. In particular `Γ₁^{(g)}(N)` has translation lattice `Sym_g(ℤ)`. -/
theorem translationLattice_map_Gamma1 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    translationLattice ((Gamma1 l f).map (map l (Int.castRingHom ℝ))) =
      translationLattice (siegelModularGroup l) := by
  refine le_antisymm (translationLattice_mono (map_le_siegelModularGroup _)) fun A hA ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_translationLattice_siegelModularGroup_iff.1 hA
  refine mem_translationLattice_map_iff.2 ⟨T, hT, ?_, rfl⟩
  rw [mem_Gamma1_iff, coe_translationInt]
  simp

/-- **The translation lattice of `Γ₀(f)`** is `Sym_g(ℤ)` for every `f`. In particular
`Γ₀^{(g)}(N)` has translation lattice `Sym_g(ℤ)`. -/
theorem translationLattice_map_Gamma0 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    translationLattice ((Gamma0 l f).map (map l (Int.castRingHom ℝ))) =
      translationLattice (siegelModularGroup l) :=
  le_antisymm (translationLattice_mono (map_le_siegelModularGroup _)) <|
    (translationLattice_map_Gamma1 f).symm.le.trans <|
      translationLattice_mono (Subgroup.map_mono (Gamma1_le_Gamma0 f))

/-- A real symplectic matrix equal to `-1` is the image of the integral symplectic matrix `-1`. -/
private theorem eq_map_neg_one {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ = map l (Int.castRingHom ℝ) ⟨-1, neg_mem (one_mem _)⟩ :=
  Subtype.ext <| Units.ext <| by
    ext i j
    simp [hγ, Matrix.one_apply, apply_ite]

/-- `-1` lies in the image of `Γ_g(N)` in `Sp_{2g}(ℝ)` exactly when `N ∣ 2`, that is, for `N ≥ 1`,
when `N ≤ 2`. -/
theorem mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one [Nonempty l] {N : ℕ}
    {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ)) ↔ N ∣ 2 := by
  rw [eq_map_neg_one hγ, Subgroup.mem_map_iff_mem (map_injective Int.cast_injective),
    mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one rfl]
  simpa using ZMod.natCast_eq_zero_iff 2 N

/-- `-1` lies in the image of `Γ₀^{(g)}(N)` in `Sp_{2g}(ℝ)` for every `N`. -/
theorem mem_map_Gamma0_of_coe_eq_neg_one [Nonempty l] {N : ℕ} {γ : GLSymplectic l ℝ}
    (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma0 l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ)) := by
  rw [eq_map_neg_one hγ]
  exact Subgroup.mem_map_of_mem _ (mem_Gamma0_of_coe_eq_neg_one rfl)

end GLSymplectic

end TauCeti
