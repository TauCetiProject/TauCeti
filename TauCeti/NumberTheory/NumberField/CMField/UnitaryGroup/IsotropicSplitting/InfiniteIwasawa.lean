/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Iwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact.Witt
import TauCeti.Order.Preorder.Finite

/-!
# The Iwasawa decomposition of the infinite adelic unitary group

Let `E` be a CM field, `E_∞` its infinite adeles, `s` a sign vector and
`G_∞(s) = U(diag s)(E_∞)` the infinite adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`), with infinite compact factor
`K_∞(s) = U(n) ∩ U(diag s)` (`TauCeti.infiniteAdelicUnitaryGroup.maxCompact`). Let `S` be an
isotropic splitting (`TauCeti.IsotropicSplitting`) of `diag s` over `E_∞` along `p`, with
isotropic frame `k` and core Gram matrix `A₀`. This file proves the archimedean component of the
Iwasawa decomposition `G = P K_max`: for every ranking `wt` of the frame by a preorder and every
`g ∈ G_∞(s)` there is `κ ∈ K_∞(s)` such that `g κ k = k b` with `b ∈ GL_p(E_∞)` block upper
triangular for `wt`. Given moreover a unit `j` of `E_∞` with `star j = -j`, `g κ = n(c, z) m(b, g₀)`
is a unipotent element times the Levi element `m(b, g₀)`, whose components are the same `b` and
some `g₀` in the unitary group of the core form `A₀`. The finite component is
`TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`.

## Main results

* `IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`:
  the Iwasawa decomposition at the infinite places, `g κ k = k b` with `κ ∈ K_∞(s)` and `b` block
  triangular.
* `IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi`:
  for a unit `j` with `star j = -j`, the same with `g κ = n(c, z) m(b, g₀)`, where `b` is block
  triangular for `wt` and `g₀` lies in the unitary group of `A₀`.

## Method

The first statement is the abstract Witt-to-Iwasawa factorization
`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`, with the orthonormal frames as
distinguished class and the block triangular group of a ranking `r : p → ℕ` that strictly
increases along `wt` (`TauCeti.exists_injective_nat_lt_of_apply_lt`); triangularity for `r`
implies it for `wt`. A left invertible frame over `E_∞` is made orthonormal by a block triangular
change of basis (`TauCeti.exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one`,
block triangular Gram–Schmidt at each infinite place), and two orthonormal isotropic frames have
the same Gram matrices for `1` and for `diag s`, so `K_∞(s)` carries one to the other by Witt's
theorem (`TauCeti.infiniteAdelicUnitaryGroup.exists_mem_maxCompact_mul_eq`). The second is then
the Levi decomposition `TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`.

## Provenance

The infinite component of `New.Space.Splitting.exists_mem_maxCompact_actsOnFrame` and
`New.Space.Splitting.iwasawa` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where it is applied at each infinite place with `New.exists_orthonormal_mul`. Here the
infinite places are treated together over `E_∞`, for any isotropic splitting of `diag s`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
-/

public section

open Matrix NumberField

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {ι n₀ p α : Type*} [Fintype ι] [DecidableEq ι] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] [Preorder α] {s : ι → ℤˣ} {A₀ : Matrix n₀ n₀ (InfiniteAdeleRing E)}

/-- **The Iwasawa decomposition at the infinite places.** Let `S` be an isotropic splitting of
`diag s` over `E_∞` with isotropic frame `k`. For every ranking `wt` of the frame by a preorder
and every `g ∈ G_∞(s)` there is `κ ∈ K_∞(s)` such that `g κ k = k b` for some `b ∈ GL_p(E_∞)`
block upper triangular for `wt`. -/
theorem exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul
    (S : IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) A₀ p)
    (wt : p → α) (g : infiniteAdelicUnitaryGroup E s) :
    ∃ κ ∈ infiniteAdelicUnitaryGroup.maxCompact E s,
      ∃ b : GL p (InfiniteAdeleRing E), (b : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
        (((g * κ : infiniteAdelicUnitaryGroup E s) : GL ι (InfiniteAdeleRing E)) :
          Matrix ι ι (InfiniteAdeleRing E)) * S.k =
            S.k * (b : Matrix p p (InfiniteAdeleRing E)) := by
  -- The distinguished frames are the orthonormal ones, the compact set is `K_∞(s)`, and `b` is
  -- block triangular for a refinement `r : p → ℕ` of `wt`.
  obtain ⟨r, -, hr⟩ := exists_injective_nat_lt_of_apply_lt wt
  obtain ⟨κ, hκ, b, hb, h⟩ := S.exists_mul_mul_k_eq_k_mul_of_witt (P := fun X ↦ Xᴴ * X = 1)
    (C := (infiniteAdelicUnitaryGroup.maxCompact E s : Set (infiniteAdelicUnitaryGroup E s)))
    (B := blockTriangularGroup (InfiniteAdeleRing E) r) g
    (fun ⟨_, hL⟩ ↦
      let ⟨b, hb, hX⟩ := exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one r hL
      ⟨b, mem_blockTriangularGroup_iff.mpr hb, hX⟩)
    (fun hX hY hX₀ hY₀ ↦ infiniteAdelicUnitaryGroup.exists_mem_maxCompact_mul_eq
      (hX.trans hY.symm) (hX₀.trans hY₀.symm))
  exact ⟨κ, hκ, b, fun _ _ hij ↦ mem_blockTriangularGroup_iff.mp hb (hr _ _ hij), h⟩

/-- **The Iwasawa decomposition at the infinite places, with the Levi decomposition.** Under the
hypotheses of `exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`, for a unit
`j` of `E_∞` with `star j = -j`, every `g ∈ G_∞(s)` has a right translate `g κ`, `κ ∈ K_∞(s)`,
that is the product `n(c, z) m(b, g₀)` of a unipotent element and the Levi element of some
`b ∈ GL_p(E_∞)` block upper triangular for `wt` and some `g₀` in the unitary group of the core. -/
theorem exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi
    (S : IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) A₀ p)
    {j : (InfiniteAdeleRing E)ˣ} (hj : star (j : InfiniteAdeleRing E) = -j) (wt : p → α)
    (g : infiniteAdelicUnitaryGroup E s) :
    ∃ κ ∈ infiniteAdelicUnitaryGroup.maxCompact E s,
      ∃ b : GL p (InfiniteAdeleRing E), (b : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
        ∃ (c : Matrix n₀ p (InfiniteAdeleRing E)) (z : Matrix p p (InfiniteAdeleRing E))
          (g₀ : unitaryGroupOf A₀),
          g * κ = S.unipotent hj c z * S.levi (b, g₀) := by
  obtain ⟨κ, hκ, b, hb, h⟩ :=
    S.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul wt g
  obtain ⟨c, z, ⟨b', g₀⟩, hx, hb', -⟩ := S.exists_eq_unipotent_mul_levi hj (g * κ) h
  obtain rfl : b' = b := Units.ext hb'
  exact ⟨κ, hκ, b', hb, c, z, g₀, hx⟩

end TauCeti.IsotropicSplitting
