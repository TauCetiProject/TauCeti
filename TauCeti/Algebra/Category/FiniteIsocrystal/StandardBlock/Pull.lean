/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Induction
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Data.Nat.GCD
import TauCeti.Data.Nat.ModEq

/-!
# The pull of a standard block

Let `σ` and `σ'` be automorphisms of a field `L` with `σ' = σ ^ f`, and let `σ` fix a nonzero
`π ∈ L`. The standard block `D(s, r)` over `(L, σ)` is `L ^ r` with the Frobenius
`Φ e_i = e_(i+1)` for `i < r - 1` and `Φ e_(r-1) = π ^ s • e_0`. This file computes its pull, that
is, `L ^ r` with the Frobenius `Φ ^ f`, for `r > 0`. With `g = gcd(f, r)`, it is the direct sum of
`g` copies of `D(s * (f / g), r / g)` over `(L, σ')`.

The reason is that `Φ ^ f` moves the line of `e_i` to the line of `e_((i + f) mod r)`. This
permutation of the indices has the `g` cycles of `0, …, g - 1`, each of length `r / g`, and
`(Φ ^ f) ^ (r / g) = Φ ^ (r * (f / g))` multiplies every `e_i` by `π ^ (s * (f / g))`. So `e_j`
generates a copy of `D(s * (f / g), r / g)` for each `j < g`, and the `g * (r / g) = r` vectors
`Φ ^ (f * k + j) e_0` are nonzero multiples of distinct basis vectors
(`Nat.bijective_mul_add_mod`).

The slope `s / r` becomes `f * s / r`, as in `TauCeti.FiniteIsocrystal.hasNewtonSlopes_pull`. For
`f` prime to `r` there is one summand, `D(s * f, r)`. For `f = r` there are `r` summands `D(s, 1)`.
When `L` is the completed maximal unramified extension of a nonarchimedean local field `E`, with
arithmetic Frobenius `σ` and a uniformizer `π` of `E`, this is the coefficient extension of
`D(s, r)` to the unramified extension of `E` of degree `f`.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockPullIso`: the isomorphism from the direct sum of
  `g = gcd(f, r)` copies of `D(s * (f / g), r / g)` to the pull of `D(s, r)`.

## Main results

* `TauCeti.FiniteIsocrystal.standardBlockPullIso_hom_hom_single`: the `k`-th basis vector of the
  `j`-th summand goes to `π ^ (s * ((f * k + j) / r)) e_((f * k + j) mod r)`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, after Proposition 8.2.8.

The construction of the isomorphism follows the one of
`TauCeti.FiniteIsocrystal.standardBlockTensorIso` in
`TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Tensor`: a sum of maps out of standard
blocks that carries the standard basis to nonzero multiples of a permuted standard basis.
-/

public section

open CategoryTheory Function

open Fin.NatCast

universe u

namespace TauCeti.FiniteIsocrystal

variable {E E' : Type*} {L : Type u} [CommRing E] [CommRing E'] [Field L] [Algebra E L]
  [Algebra E' L] {σ : L ≃ₐ[E] L} {σ' : L ≃ₐ[E'] L} {f : ℕ} {π : L}

section Pull

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f) (hπ : π ≠ 0) (hσπ : σ π = π) (s : ℤ) (r : ℕ)
  [NeZero r]

include hσπ

/-- For `j < g = gcd(f, r)`, the vector `Φ ^ j e_0 = e_j` of the pull of `D(s, r)` is multiplied by
`π ^ (s * (f / g))` under the `(r / g)`-th iterate of the Frobenius of the pull. -/
private theorem pull_frobenius_iterate_div_gcd (j : Fin (f.gcd r)) :
    ((pull hσ).obj (standardBlock σ hπ s r)).frobenius^[r / f.gcd r]
        ((standardBlock σ hπ s r).frobenius^[j] (Pi.single 0 1)) =
      π ^ (s * (f / f.gcd r : ℕ)) •
        (standardBlock σ hπ s r).frobenius^[j] (Pi.single 0 1) := by
  have hj : (standardBlock σ hπ s r).frobenius^[j] (Pi.single 0 1) =
      Pi.single (j.castLE (Nat.le_of_dvd (NeZero.pos r) (Nat.gcd_dvd_right f r))) 1 :=
    standardBlock_frobenius_iterate_single_zero
      (j.castLE (Nat.le_of_dvd (NeZero.pos r) (Nat.gcd_dvd_right f r)))
  have hmul : f * (r / f.gcd r) = r * (f / f.gcd r) :=
    (Nat.mul_div_gcd_eq_div_gcd_mul f r).trans (Nat.mul_comm _ _)
  rw [hj, pull_obj_frobenius_iterate, hmul, standardBlock_frobenius,
    standardBlockFrobenius_iterate_single_of_dvd (σ := σ.toRingEquiv) hσπ (Nat.dvd_mul_right r _),
    Nat.mul_div_cancel_left _ (NeZero.pos r)]

/-- The morphism from `g = gcd(f, r)` copies of `D(s * (f / g), r / g)` to the pull of `D(s, r)`
whose `j`-th component sends `e_0` to `Φ ^ j e_0 = e_j`. -/
private noncomputable def pullHom :
    pi (fun _ : Fin (f.gcd r) => standardBlock σ' hπ (s * (f / f.gcd r : ℕ)) (r / f.gcd r)) ⟶
      (pull hσ).obj (standardBlock σ hπ s r) :=
  ∑ j, piπ _ j ≫ standardBlockLift _ (pull_frobenius_iterate_div_gcd hσ hπ hσπ s r j)

private theorem pullHom_hom_single (j : Fin (f.gcd r)) (k : Fin (r / f.gcd r)) :
    (pullHom hσ hπ hσπ s r).hom (Pi.single j (Pi.single k 1)) =
      (Pi.single ((f * k + j : ℕ) : Fin r) (π ^ (s * ((f * k + j) / r : ℕ))) : Fin r → L) := by
  have h : (pullHom hσ hπ hσπ s r).hom = LinearMap.lsum L (fun _ => Fin (r / f.gcd r) → L) L
      fun i => (standardBlockLift (hπ := hπ) (D := (pull hσ).obj (standardBlock σ hπ s r)) _
        (pull_frobenius_iterate_div_gcd hσ hπ hσπ s r i)).hom := by
    rw [LinearMap.lsum_apply, pullHom, hom_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (hom_comp _ _).trans (congrArg (LinearMap.comp _) (piπ_hom _ i))
  rw [h, LinearMap.lsum_piSingle, standardBlockLift_hom_single, pull_obj_frobenius_iterate,
    ← iterate_add_apply, standardBlock_frobenius,
    standardBlockFrobenius_iterate_single_zero_eq_single_natCast (σ := σ.toRingEquiv) hσπ]

private theorem isIso_pullHom : IsIso (pullHom hσ hπ hσπ s r) := by
  -- The index map `(j, k) ↦ (f * k + j) mod r` is bijective, so `pullHom` carries the standard
  -- basis to the standard basis, up to a permutation and nonzero factors.
  let φ : (Σ _ : Fin (f.gcd r), Fin (r / f.gcd r)) ≃ Fin r :=
    (Equiv.sigmaEquivProd _ _).trans
      (Equiv.ofBijective _ (Nat.bijective_mul_add_mod (m := f) (NeZero.pos r)))
  have hφ (j : Fin (f.gcd r)) (k : Fin (r / f.gcd r)) : φ ⟨j, k⟩ = ((f * k + j : ℕ) : Fin r) :=
    Fin.ext (Fin.val_natCast _ _).symm
  let b : Module.Basis (Σ _ : Fin (f.gcd r), Fin (r / f.gcd r)) L
      (Fin (f.gcd r) → Fin (r / f.gcd r) → L) := Pi.basis fun _ => Pi.basisFun L _
  have hb (j : Fin (f.gcd r)) (k : Fin (r / f.gcd r)) :
      b ⟨j, k⟩ = Pi.single j (Pi.single k 1) := by
    simp only [b, Pi.basis_apply, Pi.basisFun_apply]
  let b' : Module.Basis (Σ _ : Fin (f.gcd r), Fin (r / f.gcd r)) L (Fin r → L) :=
    ((Pi.basisFun L (Fin r)).reindex φ.symm).isUnitSMul
      (w := fun p => π ^ (s * ((f * p.2 + p.1) / r : ℕ))) fun _ => (zpow_ne_zero _ hπ).isUnit
  have hb' (j : Fin (f.gcd r)) (k : Fin (r / f.gcd r)) :
      b' ⟨j, k⟩ = Pi.single ((f * k + j : ℕ) : Fin r) (π ^ (s * ((f * k + j) / r : ℕ))) := by
    simp only [b', Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Pi.basisFun_apply, hφ, Pi.smul_single_one]
  have hlin : (pullHom hσ hπ hσπ s r).hom = (b.equiv b' (Equiv.refl _)).toLinearMap :=
    b.ext fun ⟨j, k⟩ => by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply, hb, hb',
        pullHom_hom_single]
  rw [isIso_iff_bijective, hlin]
  exact (b.equiv b' (Equiv.refl _)).bijective

/-- **The pull of a standard block.** Let `σ' = σ ^ f`, let `σ` fix `π` and let `r > 0`. With
`g = gcd(f, r)`, the pull of `D(s, r)` along `σ'` is the direct sum of `g` copies of
`D(s * (f / g), r / g)`. The `j`-th copy is generated by `e_j`
(`standardBlockPullIso_hom_hom_single`). -/
noncomputable def standardBlockPullIso :
    pi (fun _ : Fin (f.gcd r) => standardBlock σ' hπ (s * (f / f.gcd r : ℕ)) (r / f.gcd r)) ≅
      (pull hσ).obj (standardBlock σ hπ s r) :=
  haveI := isIso_pullHom hσ hπ hσπ s r
  asIso (pullHom hσ hπ hσπ s r)

/-- The isomorphism `standardBlockPullIso` sends the `k`-th basis vector of the `j`-th summand to
`Φ ^ (f * k + j) e_0`, that is, to `π ^ (s * ((f * k + j) / r)) e_((f * k + j) mod r)`. -/
@[simp]
theorem standardBlockPullIso_hom_hom_single (j : Fin (f.gcd r)) (k : Fin (r / f.gcd r)) :
    (standardBlockPullIso hσ hπ hσπ s r).hom.hom (Pi.single j (Pi.single k 1)) =
      (Pi.single ((f * k + j : ℕ) : Fin r) (π ^ (s * ((f * k + j) / r : ℕ))) : Fin r → L) :=
  pullHom_hom_single hσ hπ hσπ s r j k

end Pull

/-! ### The slopes in degree two

For `σ' = σ ^ 2`, the pull of `D(-1, 1)` has slope `-2` and its induction has slope `-1/2`. -/

section DegreeTwo

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ 2) (hπ : π ≠ 0) (hσπ : σ π = π)

include hσπ

example : ((pull hσ).obj (standardBlock σ hπ (-1) 1)).frobenius.HasNewtonSlopes π
    fun _ : Fin 1 => (-2 : ℚ) := by
  have h := hasNewtonSlopes_pull hσ hσπ (D := standardBlock σ hπ (-1) 1)
    (hasNewtonSlopes_standardBlockFrobenius (σ := σ.toRingEquiv) hσπ (-1) 1)
  have hs : (fun _ : Fin 1 => (-2 : ℚ)) =
      fun _ => ((2 : ℕ) : ℚ) * (((-1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) := by
    funext
    norm_num
  rw [hs]
  exact h

example : ((ind hσ).obj (standardBlock σ' hπ (-1) 1)).frobenius.HasNewtonSlopes π
    fun _ : Fin 2 × Fin 1 => (-1 / 2 : ℚ) := by
  have hσ'π : σ' π = π := by
    rw [← RingHom.coe_coe σ', hσ, pow_two, RingHom.mul_def, RingHom.comp_apply, RingHom.coe_coe,
      hσπ, hσπ]
  have h := hasNewtonSlopes_ind hσ hσπ (D' := standardBlock σ' hπ (-1) 1)
    (hasNewtonSlopes_standardBlockFrobenius (σ := σ'.toRingEquiv) hσ'π (-1) 1)
  have hs : (fun _ : Fin 2 × Fin 1 => (-1 / 2 : ℚ)) =
      fun _ => ((-1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by
    funext
    norm_num
  rw [hs]
  exact h

end DegreeTwo

end TauCeti.FiniteIsocrystal
