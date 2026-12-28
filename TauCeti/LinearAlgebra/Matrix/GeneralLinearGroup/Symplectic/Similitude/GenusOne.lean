/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.BlockScalar

/-!
# Genus one: the level groups of `GSp₂` and the congruence subgroups of `SL(2, ℤ)`

In genus one (`l` a singleton) every invertible `2 × 2` matrix is a symplectic similitude, with
multiplier its determinant (`TauCeti.GSp.eq_top_of_unique`, `TauCeti.GSp.multiplier_eq_det`). In
every genus `SL(2, ℤ)` maps into `GSp(l ⊕ l, R)` for every commutative ring `R`, by sending an
integer matrix `(a b; c d)` to the block-scalar similitude `(a • 1, b • 1; c • 1, d • 1)` over `R`
(`TauCeti.GSp.ofSL2Z`), which in genus one is the matrix itself. The map is injective when `l` is
nonempty and `R` has characteristic zero, for instance `R = ℤ_p`.

In genus one, along a ring morphism `f : R →+* ZMod N`, the level groups `Γ(f) ⊆ Γ₁(f) ⊆ Γ₀(f)` of
`TauCeti.GSp.Gamma`, `TauCeti.GSp.Gamma1` and `TauCeti.GSp.Gamma0` pull back to Mathlib's
congruence subgroups of `SL(2, ℤ)`:

```text
Γ(f) ∩ SL(2, ℤ) = Γ(N),    Γ₁(f) ∩ SL(2, ℤ) = Γ₁(N),    Γ₀(f) ∩ SL(2, ℤ) = Γ₀(N).
```

The reason is that every ring morphism out of `ℤ` is the cast, so `f` reduces an integer entry
exactly as `ZMod N` does; and the similitude condition `c(γ) ≡ 1` in `Γ₀(f)` is automatic on
`SL(2, ℤ)`, where the multiplier is the determinant `1`. For `R = ℤ_p` and
`f = PadicInt.toZModPow m` these are Scholze's level groups `Γ(pᵐ) ⊆ Γ₁(pᵐ) ⊆ Γ₀(pᵐ)` of
`GL₂(ℤ_p) = GSp₂(ℤ_p)`, and `N = pᵐ`. On all of `GL₂(ℤ_p)` the group `Γ₀(pᵐ)` differs from the
classical `Γ₀(pᵐ)` by the condition `det γ ≡ 1 mod pᵐ`; on `SL(2, ℤ)` the two agree.

## Main definitions

* `TauCeti.GSp.ofSL2Z`: the block-scalar morphism `SL(2, ℤ) →* GSp(l ⊕ l, R)`.

## Main results

* `TauCeti.GSp.coe_ofSL2Z`: the image of `(a b; c d)` is the block matrix with blocks `a • 1`,
  `b • 1`, `c • 1`, `d • 1`.
* `TauCeti.GSp.ofSL2Z_injective`: the morphism is injective in characteristic zero.
* `TauCeti.GSp.comap_ofSL2Z_Gamma`, `TauCeti.GSp.comap_ofSL2Z_Gamma1`,
  `TauCeti.GSp.comap_ofSL2Z_Gamma0`: the level groups along `f : R →+* ZMod N` pull back to
  `CongruenceSubgroup.Gamma N`, `CongruenceSubgroup.Gamma1 N` and `CongruenceSubgroup.Gamma0 N`.
* `TauCeti.GSp.ofSL2Z_mem_Gamma_iff`, `TauCeti.GSp.ofSL2Z_mem_Gamma1_iff`,
  `TauCeti.GSp.ofSL2Z_mem_Gamma0_iff`: the same comparisons as membership criteria.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), §3.1, Definition 3.1.1 and the sentences after it.
-/

public section

open Matrix MatrixGroups

namespace TauCeti

namespace GSp

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R]

/-- **`SL(2, ℤ)` in the similitude group**: an integer matrix `(a b; c d)` of determinant one, read
over `R` as the block-scalar similitude (`TauCeti.GSp.blockScalar`) with blocks `a • 1`, `b • 1`,
`c • 1`, `d • 1` (`TauCeti.GSp.coe_ofSL2Z`). It is injective in characteristic zero for nonempty `l`
(`TauCeti.GSp.ofSL2Z_injective`). -/
noncomputable def ofSL2Z : SL(2, ℤ) →* GSp l R :=
  (blockScalar l).comp (SpecialLinearGroup.mapGL R)

variable {l R}

/-- **The image of `(a b; c d) ∈ SL(2, ℤ)`** is the block matrix with scalar `l × l` blocks
`a • 1`, `b • 1`, `c • 1`, `d • 1` over `R`. -/
@[simp]
theorem coe_ofSL2Z (γ : SL(2, ℤ)) :
    ((ofSL2Z l R γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks ((γ 0 0 : R) • 1) ((γ 0 1 : R) • 1) ((γ 1 0 : R) • 1) ((γ 1 1 : R) • 1) := by
  rw [ofSL2Z, MonoidHom.comp_apply, coe_blockScalar]
  simp

/-- The image of `γ ∈ SL(2, ℤ)` has multiplier `1`. -/
@[simp]
theorem multiplier_ofSL2Z [Nonempty l] (γ : SL(2, ℤ)) : multiplier l R (ofSL2Z l R γ) = 1 := by
  rw [ofSL2Z, MonoidHom.comp_apply, multiplier_blockScalar, SpecialLinearGroup.det_mapGL]

/-- The morphism `SL(2, ℤ) →* GSp(l ⊕ l, R)` commutes with change of value ring. -/
@[simp]
theorem map_ofSL2Z {S : Type*} [CommRing S] (f : R →+* S) (γ : SL(2, ℤ)) :
    map l f (ofSL2Z l R γ) = ofSL2Z l S γ := by
  rw [ofSL2Z, ofSL2Z, MonoidHom.comp_apply, MonoidHom.comp_apply, map_blockScalar]
  congr 1
  ext i j
  simp

/-- **`SL(2, ℤ)` embeds in the similitude group over a ring of characteristic zero**, such as `ℤ_p`,
for nonempty `l`. -/
theorem ofSL2Z_injective [Nonempty l] [CharZero R] : Function.Injective (ofSL2Z l R) := by
  intro γ δ h
  obtain ⟨i⟩ := ‹Nonempty l›
  have hc {a b : ℤ} (hab : (a : R) • (1 : Matrix l l R) = (b : R) • 1) : a = b := by
    simpa using congrFun (congrFun hab i) i
  have hb := congrArg (fun g : GSp l R ↦ ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)) h
  simp only [coe_ofSL2Z, fromBlocks_inj] at hb
  ext a b
  fin_cases a <;> fin_cases b
  exacts [hc hb.1, hc hb.2.1, hc hb.2.2.1, hc hb.2.2.2]

/-! ### The level groups on `SL(2, ℤ)` -/

variable [Unique l] {N : ℕ} (f : R →+* ZMod N)

/-- **`Γ(f) ∩ SL(2, ℤ) = Γ(N)`**: an element of `SL(2, ℤ)` reduces to the identity along
`f : R →+* ZMod N` exactly when it lies in Mathlib's principal congruence subgroup of level `N`.
For `f = PadicInt.toZModPow m` this is `Γ(pᵐ) ∩ SL(2, ℤ) = Γ(pᵐ)`. -/
theorem comap_ofSL2Z_Gamma : (Gamma l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma_mem,
    ← fromBlocks_one, fromBlocks_map, fromBlocks_inj]
  simp only [← Matrix.ext_iff, map_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
    Matrix.one_apply_eq, Matrix.zero_apply, map_intCast, Unique.forall_iff]

/-- **`Γ₁(f) ∩ SL(2, ℤ) = Γ₁(N)`**: an element `(a b; c d)` of `SL(2, ℤ)` reduces to `(1 ∗; 0 1)`
along `f : R →+* ZMod N` exactly when `a ≡ d ≡ 1` and `c ≡ 0` modulo `N`. -/
theorem comap_ofSL2Z_Gamma1 :
    (Gamma1 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma1 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma1_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma1_mem]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, ← Matrix.ext_iff,
    map_apply, Matrix.smul_apply, smul_eq_mul, mul_one, Matrix.one_apply_eq, Matrix.zero_apply,
    map_intCast, Unique.forall_iff]
  tauto

/-- **`Γ₀(f) ∩ SL(2, ℤ) = Γ₀(N)`**: an element `(a b; c d)` of `SL(2, ℤ)` reduces to a block
upper-triangular matrix of multiplier `1` along `f : R →+* ZMod N` exactly when `c ≡ 0` modulo
`N`. The multiplier condition is automatic, the multiplier being the determinant `1`. -/
theorem comap_ofSL2Z_Gamma0 :
    (Gamma0 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma0 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma0_iff, multiplier_ofSL2Z, coe_ofSL2Z,
    CongruenceSubgroup.Gamma0_mem]
  simp only [toBlocks_fromBlocks₂₁, ← Matrix.ext_iff, map_apply, Matrix.smul_apply, smul_eq_mul,
    mul_one, Matrix.one_apply_eq, Matrix.zero_apply, map_intCast, Unique.forall_iff, Units.val_one, map_one, and_true]

-- Fire before the general `mem_Gamma_iff`, `mem_Gamma1_iff` and `mem_Gamma0_iff`, which would
-- unfold membership into block-matrix equations.
/-- **Membership of `SL(2, ℤ)` in `Γ(f)`**: the image of `γ` reduces to the identity along
`f : R →+* ZMod N` exactly when `γ` lies in Mathlib's principal congruence subgroup `Γ(N)`. -/
@[simp high]
theorem ofSL2Z_mem_Gamma_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma l f ↔ γ ∈ CongruenceSubgroup.Gamma N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma f) γ

/-- **Membership of `SL(2, ℤ)` in `Γ₁(f)`**: the image of `γ` lies in `Γ₁(f)` exactly when `γ`
lies in Mathlib's congruence subgroup `Γ₁(N)`. -/
@[simp high]
theorem ofSL2Z_mem_Gamma1_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma1 l f ↔ γ ∈ CongruenceSubgroup.Gamma1 N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma1 f) γ

/-- **Membership of `SL(2, ℤ)` in `Γ₀(f)`**: the image of `γ` lies in `Γ₀(f)` exactly when `γ`
lies in Mathlib's congruence subgroup `Γ₀(N)`. -/
@[simp high]
theorem ofSL2Z_mem_Gamma0_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma0 l f ↔ γ ∈ CongruenceSubgroup.Gamma0 N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma0 f) γ

end GSp

end TauCeti
