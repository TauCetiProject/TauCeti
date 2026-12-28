/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.BlockScalar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The level groups of `GSp` and the congruence subgroups of `SL(2, ℤ)`

For every commutative ring `R` the group `SL(2, ℤ)` maps into `GSp(l ⊕ l, R)` by block-scalar
similitudes (`TauCeti.GSp.ofSL2Z`). In genus one (`l` a singleton) every invertible `2 × 2` matrix
is a symplectic similitude, with multiplier its determinant (`TauCeti.GSp.eq_top_of_unique`,
`TauCeti.GSp.multiplier_eq_det`), and an integer matrix goes to itself, read over `R`.

For nonempty `l` and a ring morphism `f : R →+* ZMod N`, the level groups `Γ(f) ⊆ Γ₁(f) ⊆ Γ₀(f)` of
`TauCeti.GSp.Gamma`, `TauCeti.GSp.Gamma1` and `TauCeti.GSp.Gamma0` pull back to Mathlib's
congruence subgroups of `SL(2, ℤ)`:

```text
Γ(f) ∩ SL(2, ℤ) = Γ(N),    Γ₁(f) ∩ SL(2, ℤ) = Γ₁(N),    Γ₀(f) ∩ SL(2, ℤ) = Γ₀(N).
```

The reason is that every ring morphism out of `ℤ` is the cast, so `f` reduces an integer entry
exactly as `ZMod N` does; and the similitude condition `c(γ) ≡ 1` in `Γ₀(f)` is automatic on
`SL(2, ℤ)`, where the multiplier is the determinant `1`. In genus one, for `R = ℤ_p` and
`f = PadicInt.toZModPow m` these are Scholze's level groups `Γ(pᵐ) ⊆ Γ₁(pᵐ) ⊆ Γ₀(pᵐ)` of
`GL₂(ℤ_p) = GSp₂(ℤ_p)`, and `N = pᵐ`. On all of `GL₂(ℤ_p)` the group `Γ₀(pᵐ)` differs from the
classical `Γ₀(pᵐ)` by the condition `det γ ≡ 1 mod pᵐ`; on `SL(2, ℤ)` the two agree.

## Main results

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

variable {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l] {R : Type*} [CommRing R]
  {N : ℕ} (f : R →+* ZMod N)

omit [Fintype l] in
/-- A scalar matrix with integer entry `a` reduces along `f : R →+* ZMod N` to the scalar matrix of
`b` exactly when `a` is `b` modulo `N`. -/
private theorem map_intCast_smul_one_eq_iff {a : ℤ} {b : ZMod N} :
    ((a : R) • (1 : Matrix l l R)).map f = b • 1 ↔ (a : ZMod N) = b := by
  rw [Matrix.map_smul' f _ _ (map_mul f), Matrix.map_one f (map_zero f) (map_one f), map_intCast,
    smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_eq_diagonal_iff, forall_const]

/-- **`Γ(f) ∩ SL(2, ℤ) = Γ(N)`**: an element of `SL(2, ℤ)` reduces to the identity along
`f : R →+* ZMod N` exactly when it lies in Mathlib's principal congruence subgroup of level `N`.
For `f = PadicInt.toZModPow m` this is `Γ(pᵐ) ∩ SL(2, ℤ) = Γ(pᵐ)`. -/
theorem comap_ofSL2Z_Gamma : (Gamma l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma_mem,
    ← fromBlocks_one, fromBlocks_map, fromBlocks_inj, ← one_smul (ZMod N) (1 : Matrix l l (ZMod N)),
    ← zero_smul (ZMod N) (1 : Matrix l l (ZMod N))]
  simp only [map_intCast_smul_one_eq_iff]

/-- **`Γ₁(f) ∩ SL(2, ℤ) = Γ₁(N)`**: an element `(a b; c d)` of `SL(2, ℤ)` reduces to `(1 ∗; 0 1)`
along `f : R →+* ZMod N` exactly when `a ≡ d ≡ 1` and `c ≡ 0` modulo `N`. -/
theorem comap_ofSL2Z_Gamma1 :
    (Gamma1 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma1 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma1_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma1_mem,
    ← one_smul (ZMod N) (1 : Matrix l l (ZMod N)), ← zero_smul (ZMod N) (1 : Matrix l l (ZMod N))]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    map_intCast_smul_one_eq_iff]
  tauto

/-- **`Γ₀(f) ∩ SL(2, ℤ) = Γ₀(N)`**: an element `(a b; c d)` of `SL(2, ℤ)` reduces to a block
upper-triangular matrix of multiplier `1` along `f : R →+* ZMod N` exactly when `c ≡ 0` modulo
`N`. The multiplier condition is automatic, the multiplier being the determinant `1`. -/
theorem comap_ofSL2Z_Gamma0 :
    (Gamma0 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma0 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma0_iff, multiplier_ofSL2Z, coe_ofSL2Z,
    CongruenceSubgroup.Gamma0_mem, toBlocks_fromBlocks₂₁, Units.val_one, map_one,
    and_iff_left rfl, ← zero_smul (ZMod N) (1 : Matrix l l (ZMod N)), map_intCast_smul_one_eq_iff]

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
