/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel
public import Mathlib.GroupTheory.Commensurable
import TauCeti.Data.Matrix.Block

/-!
# Arithmetic subgroups of the real symplectic group

Siegel modular forms of degree `g` are automorphic under subgroups of the real symplectic group
`Sp_{2g}(ℝ)` (`TauCeti.GLSymplectic (Fin g) ℝ`) that are commensurable with the **Siegel modular
group** `Γ_g`, the image of `Sp_{2g}(ℤ)`. This file sets up these groups, generalising Mathlib's
degree-one theory of `Subgroup.IsArithmetic` from `GL(2, ℝ)` to the symplectic group of an
arbitrary finite index type `l`.

The congruence level subgroups `Γ(f)`, `Γ₁(f)` and `Γ₀(f)` of the symplectic group at a ring
morphism `f` (`TauCeti.GLSymplectic.Gamma`, `TauCeti.GLSymplectic.Gamma1`,
`TauCeti.GLSymplectic.Gamma0`) are defined in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel`. For
`f = Int.castRingHom (ZMod N)` they are Siegel's `Γ_g(N)`, `Γ₁^{(g)}(N)` and `Γ₀^{(g)}(N)`, and
here they are read in `Sp_{2g}(ℝ)` through their images.

`TauCeti.GLSymplectic.siegelModularGroup l` is the image `Γ_g` of `Sp_{2g}(ℤ)` in `Sp_{2g}(ℝ)`,
and a subgroup of `Sp_{2g}(ℝ)` is **arithmetic** (`TauCeti.GLSymplectic.IsArithmetic`) if it is
commensurable with `Γ_g`. The image of a subgroup of `Sp_{2g}(ℤ)` is arithmetic exactly when the
subgroup has finite index (`TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`).
Consequently every **congruence subgroup**, a subgroup `Γ` with `Γ(f) ≤ Γ ≤ Γ_g` for a reduction
`f` of `ℤ` onto a finite ring, is arithmetic (`TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`).
In particular the images of `Γ_g(N)`, `Γ₁^{(g)}(N)` and `Γ₀^{(g)}(N)` are arithmetic for `N ≥ 1`.
For `N = 0`, reduction is the identity of `ℤ`, so `Γ_g(0)` is trivial.

The **translation group** (group of strict periods) `L_Γ` of a subgroup `Γ ≤ Sp_{2g}(ℝ)`
(`TauCeti.GLSymplectic.strictPeriods`) is the additive group of the real matrices `S` whose
translation `n(S) = (1 S; 0 1)` (`TauCeti.GLSymplectic.upperUnipotent`) lies in `Γ`; its elements
are symmetric. A function invariant under `Γ` is periodic under `τ ↦ τ + S` for `S ∈ L_Γ`, so
`L_Γ` indexes Fourier expansions. For arithmetic `Γ` it is a lattice in the symmetric real
matrices; this file does not prove that in general, but computes it in the basic cases: for the
Siegel modular group, `Γ₁(f)` and `Γ₀(f)` it is `Sym_g(ℤ)`, the symmetric integral matrices,
while for `Γ(f)` it consists of the symmetric integral matrices killed by `f`, which for `Γ_g(N)`
is `N · Sym_g(ℤ)`.

Finally, `-1` lies in `Γ₀^{(g)}(N)` for every `N`, and in `Γ_g(N)` exactly when `N ∣ 2`, that is,
for `N ≥ 1`, exactly when `N ≤ 2`.

## Main definitions

* `TauCeti.GLSymplectic.siegelModularGroup`: the Siegel modular group `Γ_g ≤ Sp_{2g}(ℝ)`.
* `TauCeti.GLSymplectic.IsArithmetic`: commensurability with `Γ_g`.
* `TauCeti.GLSymplectic.strictPeriods`: the translation group `L_Γ`.

## Main results

* `TauCeti.GLSymplectic.mem_siegelModularGroup_iff`: membership in `Γ_g`.
* `TauCeti.GLSymplectic.isArithmetic_map_iff_finiteIndex`: images of subgroups of `Sp_{2g}(ℤ)`
  are arithmetic exactly when they have finite index.
* `TauCeti.GLSymplectic.isArithmetic_of_map_Gamma_le`: congruence subgroups are arithmetic.
* `TauCeti.GLSymplectic.mem_strictPeriods_iff_upperUnipotent_mem`: `S ∈ L_Γ` exactly when `S`
  is symmetric and `n(S) ∈ Γ`.
* `TauCeti.GLSymplectic.mem_strictPeriods_map_iff`: the translation group of the image of a
  subgroup `Γ ≤ Sp_{2g}(ℤ)` consists of the real images of the symmetric integral `T` with
  `n(T) ∈ Γ`.
* `TauCeti.GLSymplectic.mem_strictPeriods_siegelModularGroup_iff`,
  `TauCeti.GLSymplectic.mem_strictPeriods_map_Gamma_iff`,
  `TauCeti.GLSymplectic.mem_strictPeriods_map_Gamma_zmod_iff`,
  `TauCeti.GLSymplectic.strictPeriods_map_Gamma1`,
  `TauCeti.GLSymplectic.strictPeriods_map_Gamma0`: the translation groups of `Γ_g`,
  `Γ(f)`, `Γ_g(N)`, `Γ₁(f)` and `Γ₀(f)`.
* `TauCeti.GLSymplectic.mem_siegelModularGroup_of_coe_eq_neg_one`,
  `TauCeti.GLSymplectic.mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one`,
  `TauCeti.GLSymplectic.mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one` and
  `TauCeti.GLSymplectic.mem_map_Gamma0_of_coe_eq_neg_one`: `-1 ∈ Γ_g`, `-1 ∈ Γ(f)` exactly when
  `f` kills `2`, so `-1 ∈ Γ_g(N)` exactly when `N ∣ 2`, and `-1 ∈ Γ₀(f)` for every `f`, in
  particular `-1 ∈ Γ₀^{(g)}(N)`.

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

/-! ### The Siegel modular group and arithmetic subgroups -/

variable (l) in
/-- The **Siegel modular group** `Γ_g`: the image of the integral symplectic group `Sp_{2g}(ℤ)`
in the real symplectic group `Sp_{2g}(ℝ)`. -/
def siegelModularGroup : Subgroup (GLSymplectic l ℝ) :=
  (map l (Int.castRingHom ℝ)).range

variable (l) in
/-- The Siegel modular group is the range of the inclusion `Sp_{2g}(ℤ) → Sp_{2g}(ℝ)`. -/
theorem siegelModularGroup_eq_range :
    siegelModularGroup l = (map l (Int.castRingHom ℝ)).range := by
  rw [siegelModularGroup]

/-- Membership in the Siegel modular group: being the real image of an integral symplectic
matrix. -/
@[simp]
theorem mem_siegelModularGroup_iff {γ : GLSymplectic l ℝ} :
    γ ∈ siegelModularGroup l ↔ ∃ M, map l (Int.castRingHom ℝ) M = γ := by
  rw [siegelModularGroup_eq_range, MonoidHom.mem_range]

variable (l) in
/-- The Siegel modular group is the image of the whole integral symplectic group. -/
theorem siegelModularGroup_eq_map_top :
    siegelModularGroup l = (⊤ : Subgroup (GLSymplectic l ℤ)).map (map l (Int.castRingHom ℝ)) := by
  rw [siegelModularGroup_eq_range, MonoidHom.range_eq_map]

/-- The image of every subgroup of `Sp_{2g}(ℤ)` lies in the Siegel modular group. -/
theorem map_le_siegelModularGroup (Γ : Subgroup (GLSymplectic l ℤ)) :
    Γ.map (map l (Int.castRingHom ℝ)) ≤ siegelModularGroup l :=
  siegelModularGroup_eq_range l ▸ Subgroup.map_le_range _ Γ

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
  rw [isArithmetic_iff, siegelModularGroup_eq_map_top,
    Subgroup.Commensurable.map_injective_iff (map_injective Int.cast_injective),
    Subgroup.Commensurable.top_right_iff]

/-- The image of a finite-index subgroup of `Sp_{2g}(ℤ)` is arithmetic. -/
instance (Γ : Subgroup (GLSymplectic l ℤ)) [Γ.FiniteIndex] :
    IsArithmetic (Γ.map (map l (Int.castRingHom ℝ))) :=
  isArithmetic_map_iff_finiteIndex.2 ‹_›

/-- The preimage in `Sp_{2g}(ℤ)` of an arithmetic subgroup has finite index. -/
instance IsArithmetic.finiteIndex_comap (Γ : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ] :
    (Γ.comap (map l (Int.castRingHom ℝ))).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap, ← siegelModularGroup_eq_range]
  exact IsArithmetic.is_commensurable.1.relIndex_ne_zero

/-- The intersection of two arithmetic subgroups is arithmetic. -/
instance IsArithmetic.inf (Γ Γ' : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ]
    [IsArithmetic Γ'] : IsArithmetic (Γ ⊓ Γ') :=
  ⟨IsArithmetic.is_commensurable.inf_left IsArithmetic.is_commensurable⟩

/-- **Congruence subgroups are arithmetic**: for a ring morphism `f` from `ℤ` to a finite ring, a
subgroup `Γ` of `Sp_{2g}(ℝ)` with `Γ(f) ≤ Γ ≤ Γ_g` is arithmetic. For
`f = Int.castRingHom (ZMod N)` with `N ≥ 1` these are the subgroups with `Γ_g(N) ≤ Γ ≤ Γ_g`. The
bound `Γ ≤ Γ_g` is needed: a subgroup of `Sp_{2g}(ℝ)` containing `Γ_g(N)` need not be
commensurable with `Γ_g`. -/
theorem isArithmetic_of_map_Gamma_le {S : Type*} [CommRing S] [Finite S] {f : ℤ →+* S}
    {Γ : Subgroup (GLSymplectic l ℝ)} (hf : (Gamma l f).map (map l (Int.castRingHom ℝ)) ≤ Γ)
    (hΓ : Γ ≤ siegelModularGroup l) : IsArithmetic Γ := by
  rw [← Subgroup.map_comap_eq_self hΓ, isArithmetic_map_iff_finiteIndex]
  exact Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 hf)

/-! ### Translation groups -/

/-- The **translation group** `L_Γ` of a subgroup `Γ` of `Sp_{2g}(ℝ)`: the symmetric real
matrices `S` whose translation `n(S) = (1 S; 0 1)` lies in `Γ`. Since `n(S) n(T) = n(S + T)`, it is
an additive subgroup. The symmetry condition is no restriction: any element of `Γ` with matrix
`(1 S; 0 1)` forces `S` to be symmetric (`TauCeti.GLSymplectic.mem_strictPeriods_iff`).
A form invariant under `Γ` is periodic under `τ ↦ τ + S` for `S ∈ L_Γ`, which indexes its Fourier
expansion. For arithmetic `Γ` it is a lattice in the symmetric real matrices, which is not
proved here; in general it need not be discrete (for `Γ = ⊤` it is every symmetric matrix). The
name follows its analogue, Mathlib's degree-one `Subgroup.strictPeriods`. -/
def strictPeriods (Γ : Subgroup (GLSymplectic l ℝ)) : AddSubgroup (Matrix l l ℝ) where
  carrier := {S | ∃ hS : S.IsSymm, upperUnipotent S hS ∈ Γ}
  add_mem' := fun ⟨hS, hSΓ⟩ ⟨hT, hTΓ⟩ ↦
    ⟨hS.add hT, by rw [upperUnipotent_add hS hT]; exact Γ.mul_mem hSΓ hTΓ⟩
  zero_mem' := ⟨isSymm_zero, by rw [upperUnipotent_zero]; exact Γ.one_mem⟩
  neg_mem' := fun ⟨hS, hSΓ⟩ ↦ ⟨hS.neg, by rw [← inv_upperUnipotent hS]; exact Γ.inv_mem hSΓ⟩

/-- Membership in the translation group, through the translation element: `S ∈ L_Γ` exactly
when `S` is symmetric and `n(S) ∈ Γ`. -/
theorem mem_strictPeriods_iff_upperUnipotent_mem {Γ : Subgroup (GLSymplectic l ℝ)}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods Γ ↔ ∃ hS : S.IsSymm, upperUnipotent S hS ∈ Γ :=
  Iff.rfl

/-- The translation group is monotone in the group. -/
theorem strictPeriods_mono {Γ Γ' : Subgroup (GLSymplectic l ℝ)} (h : Γ ≤ Γ') :
    strictPeriods Γ ≤ strictPeriods Γ' :=
  fun _ ⟨hS, hSΓ⟩ ↦ ⟨hS, h hSΓ⟩

/-- The elements of a translation group are symmetric. -/
theorem isSymm_of_mem_strictPeriods {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ}
    (hS : S ∈ strictPeriods Γ) : S.IsSymm :=
  hS.1

/-- Membership in the translation group: some element of `Γ` has matrix `(1 S; 0 1)`. Such an
`S` is automatically symmetric, since `(1 S; 0 1)` is symplectic only for symmetric `S`. -/
theorem mem_strictPeriods_iff {Γ : Subgroup (GLSymplectic l ℝ)} {S : Matrix l l ℝ} :
    S ∈ strictPeriods Γ ↔
      ∃ γ ∈ Γ, ((γ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = fromBlocks 1 S 0 1 := by
  refine ⟨fun ⟨hS, h⟩ ↦ ⟨_, h, coe_upperUnipotent S hS⟩, fun ⟨γ, hγ, hγS⟩ ↦ ?_⟩
  have h := mem_iff_mem_symplecticGroup.1 γ.property
  rw [hγS, SymplecticGroup.fromBlocks_mem_iff] at h
  have hS : S.IsSymm :=
    IsSymm.ext_iff.2 fun i j ↦ by simpa using (congrFun (congrFun h.2.1 j) i).symm
  refine ⟨hS, ?_⟩
  convert hγ
  exact Subtype.ext <| Units.ext <| (coe_upperUnipotent _ _).trans hγS.symm

/-- The translation group of the image of a subgroup `Γ` of `Sp_{2g}(ℤ)` consists of the real
images of the symmetric integral matrices `T` with `n(T) ∈ Γ`. This describes `L_Γ` for every
subgroup of the Siegel modular group. -/
theorem mem_strictPeriods_map_iff {Γ : Subgroup (GLSymplectic l ℤ)}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods (Γ.map (map l (Int.castRingHom ℝ))) ↔
      ∃ (T : Matrix l l ℤ) (hT : T.IsSymm), upperUnipotent T hT ∈ Γ ∧
        T.map ((↑) : ℤ → ℝ) = S := by
  constructor
  · intro hS
    obtain ⟨-, ⟨M, hMΓ, rfl⟩, hM⟩ := mem_strictPeriods_iff.1 hS
    simp only [coe_map, Matrix.GeneralLinearGroup.val_map_apply, Int.coe_castRingHom] at hM
    have hT :
        ((M : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂.map ((↑) : ℤ → ℝ) = S := by
      rw [← toBlocks₁₂_map, hM, toBlocks_fromBlocks₁₂]
    have hTsymm : ((M : GL (l ⊕ l) ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂.IsSymm :=
      (isSymm_map_iff (Int.cast_injective (α := ℝ))).1 (hT ▸ isSymm_of_mem_strictPeriods hS)
    have hMeq : upperUnipotent _ hTsymm = M := by
      refine map_injective (f := Int.castRingHom ℝ) Int.cast_injective <|
        Subtype.ext <| Units.ext ?_
      simp [hM, hT]
    refine ⟨_, hTsymm, ?_, hT⟩
    rw [hMeq]
    exact hMΓ
  · rintro ⟨T, hT, hTΓ, rfl⟩
    exact mem_strictPeriods_iff.2 ⟨_, ⟨upperUnipotent T hT, hTΓ, rfl⟩, by simp⟩

/-- **The translation group of the Siegel modular group** is `Sym_g(ℤ)`: the real images of the
symmetric integral matrices. -/
theorem mem_strictPeriods_siegelModularGroup_iff {S : Matrix l l ℝ} :
    S ∈ strictPeriods (siegelModularGroup l) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [siegelModularGroup_eq_map_top, mem_strictPeriods_map_iff]
  exact ⟨fun ⟨T, hT, _, hTS⟩ ↦ ⟨T, hT, hTS⟩, fun ⟨T, hT, hTS⟩ ↦ ⟨T, hT, trivial, hTS⟩⟩

/-- **The translation group of `Γ(f)`** for a ring morphism `f` out of `ℤ`: the real images of
the symmetric integral matrices whose reduction along `f` vanishes. -/
theorem mem_strictPeriods_map_Gamma_iff {R : Type*} [CommRing R] {f : ℤ →+* R}
    {S : Matrix l l ℝ} :
    S ∈ strictPeriods ((Gamma l f).map (map l (Int.castRingHom ℝ))) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ T.map f = 0 ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [mem_strictPeriods_map_iff]
  refine exists_congr fun T ↦ ⟨fun ⟨hT, hTΓ, hTS⟩ ↦ ⟨hT, ?_, hTS⟩, fun ⟨hT, hTf, hTS⟩ ↦
    ⟨hT, ?_, hTS⟩⟩
  · rw [mem_Gamma_iff, coe_upperUnipotent, fromBlocks_map, ← fromBlocks_one] at hTΓ
    simpa using (Matrix.fromBlocks_inj.1 hTΓ).2.1
  · rw [mem_Gamma_iff, coe_upperUnipotent, fromBlocks_map, hTf]
    simp

/-- **The translation group of `Γ_g(N)`** is `N · Sym_g(ℤ)`: the real images of the symmetric
integral matrices all of whose entries are divisible by `N`. -/
theorem mem_strictPeriods_map_Gamma_zmod_iff {N : ℕ} {S : Matrix l l ℝ} :
    S ∈ strictPeriods ((Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ))) ↔
      ∃ T : Matrix l l ℤ, T.IsSymm ∧ (∀ i j, (N : ℤ) ∣ T i j) ∧ T.map ((↑) : ℤ → ℝ) = S := by
  rw [mem_strictPeriods_map_Gamma_iff]
  refine exists_congr fun T ↦ and_congr_right' <| and_congr_left' ?_
  simp [← Matrix.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **The translation group of `Γ₁(f)`** is `Sym_g(ℤ)` for every `f`: integral translations have
`A = D = 1` and `C = 0`. In particular `Γ₁^{(g)}(N)` has translation group `Sym_g(ℤ)`. -/
theorem strictPeriods_map_Gamma1 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    strictPeriods ((Gamma1 l f).map (map l (Int.castRingHom ℝ))) =
      strictPeriods (siegelModularGroup l) := by
  refine le_antisymm (strictPeriods_mono (map_le_siegelModularGroup _)) fun A hA ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_strictPeriods_siegelModularGroup_iff.1 hA
  refine mem_strictPeriods_map_iff.2 ⟨T, hT, ?_, rfl⟩
  rw [mem_Gamma1_iff, coe_upperUnipotent]
  simp

/-- **The translation group of `Γ₀(f)`** is `Sym_g(ℤ)` for every `f`. In particular
`Γ₀^{(g)}(N)` has translation group `Sym_g(ℤ)`. -/
theorem strictPeriods_map_Gamma0 [Nonempty l] {S : Type*} [CommRing S] (f : ℤ →+* S) :
    strictPeriods ((Gamma0 l f).map (map l (Int.castRingHom ℝ))) =
      strictPeriods (siegelModularGroup l) :=
  le_antisymm (strictPeriods_mono (map_le_siegelModularGroup _)) <|
    (strictPeriods_map_Gamma1 f).symm.le.trans <|
      strictPeriods_mono (Subgroup.map_mono (Gamma1_le_Gamma0 f))

/-- A real symplectic matrix equal to `-1` is the image of the integral symplectic matrix `-1`. -/
private theorem eq_map_neg_one {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ = map l (Int.castRingHom ℝ) ⟨-1, neg_mem (one_mem _)⟩ :=
  Subtype.ext <| Units.ext <| by
    ext i j
    simp [hγ, Matrix.one_apply, apply_ite]

/-- `-1` lies in the Siegel modular group `Γ_g`. -/
theorem mem_siegelModularGroup_of_coe_eq_neg_one {γ : GLSymplectic l ℝ}
    (hγ : (γ : GL (l ⊕ l) ℝ) = -1) : γ ∈ siegelModularGroup l := by
  rw [eq_map_neg_one hγ]
  exact mem_siegelModularGroup_iff.2 ⟨_, rfl⟩

/-- `-1` lies in the image of `Γ(f)` in `Sp_{2g}(ℝ)` exactly when `f` kills `2`. -/
theorem mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one [Nonempty l] {S : Type*} [CommRing S]
    {f : ℤ →+* S} {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma l f).map (map l (Int.castRingHom ℝ)) ↔ (2 : S) = 0 := by
  rw [eq_map_neg_one hγ, Subgroup.mem_map_iff_mem (map_injective Int.cast_injective),
    mem_Gamma_iff_two_eq_zero_of_coe_eq_neg_one rfl]

/-- `-1` lies in the image of `Γ_g(N)` in `Sp_{2g}(ℝ)` exactly when `N ∣ 2`, that is, for `N ≥ 1`,
when `N ≤ 2`. -/
theorem mem_map_Gamma_iff_dvd_two_of_coe_eq_neg_one [Nonempty l] {N : ℕ}
    {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma l (Int.castRingHom (ZMod N))).map (map l (Int.castRingHom ℝ)) ↔ N ∣ 2 := by
  rw [mem_map_Gamma_iff_two_eq_zero_of_coe_eq_neg_one hγ]
  simpa using ZMod.natCast_eq_zero_iff 2 N

/-- `-1` lies in the image of `Γ₀(f)` in `Sp_{2g}(ℝ)` for every ring morphism `f` out of `ℤ`; in
particular `-1 ∈ Γ₀^{(g)}(N)` for every `N`. -/
theorem mem_map_Gamma0_of_coe_eq_neg_one [Nonempty l] {S : Type*} [CommRing S] {f : ℤ →+* S}
    {γ : GLSymplectic l ℝ} (hγ : (γ : GL (l ⊕ l) ℝ) = -1) :
    γ ∈ (Gamma0 l f).map (map l (Int.castRingHom ℝ)) := by
  rw [eq_map_neg_one hγ]
  exact Subgroup.mem_map_of_mem _ (mem_Gamma0_of_coe_eq_neg_one rfl)

end GLSymplectic

end TauCeti
