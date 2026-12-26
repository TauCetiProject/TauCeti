/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Pi
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.UnitaryFibers

/-!
# Congruence subgroups and finite Bessel functions over the completions along fibres

Let `T` be a middle block over the completions `E_V`, `blk` a conjugation-invariant map on places
and `T' i` the restriction of `T` to the fibre at `i`. The block `T` need not be invertible. Under
the decomposition `NumberField.IsCMField.CompletionsAt.unitaryToFibers` of the unitary group of the
split form of `T` along the fibres of `blk`, the congruence subgroups, the Bessel unipotent group
and the finite Bessel function over `E_V` are the products of those over the fibres. These are the
cases of the ring isomorphism `NumberField.IsCMField.CompletionsAt.fibersEquiv` of the statements
over a product of rings in `TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Pi`.

## Main results

* `NumberField.IsCMField.CompletionsAt.mem_besselCongruenceSubgroup_iff_fibers`: `x ∈ K(g)` over
  the integers of `E_V` exactly when each component lies in `K(gᵢ)` over the fibre, where `gᵢ`
  is the restriction of `g` (`unitsToFibers`).
* `NumberField.IsCMField.CompletionsAt.mem_besselU_iff_fibers`: the same for the Bessel unipotent
  group `TauCeti.besselU`.
* `NumberField.IsCMField.CompletionsAt.finiteBesselFunction_eq_prod_fibers`: if the character
  `ψ` of `E_V` is the product of characters of the fibres, all trivial on the integers, then the
  finite Bessel function over `E_V` is the product of those over the fibres.

## Provenance

Adapted from `mem_unitaryLevel_iff_toFibers`, `unitaryLevel_eq_comap_toFibers`,
`mem_besselU_iff_toFibers` and `extendedBesselChar_eq_prod_toFibers` in
`src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the middle block is the lattice middle block of a filling datum; here it is any middle block.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix TauCeti
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

/-- If the middle block `T` restricts to `T' i` at each fibre, then the split form of `T` restricts
to the split form of `T' i`. This is the hypothesis of `unitaryToFibers` for split forms. -/
theorem map_restrictTo_splitGram {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
    {μ : Type*} {V : Finset (HeightOneSpectrum (𝓞 E))} {T : Matrix μ μ (CompletionsAt E V)}
    {ι : Type*} [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
    {T' : ∀ i, Matrix μ μ (CompletionsAt E (fiber V blk i))}
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i) (i : ι) :
    (splitGram ϱ T).map (restrictTo (fiber_subset V blk i)) = splitGram ϱ (T' i) := by
  rw [map_splitGram, hT']

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {V : Finset (HeightOneSpectrum (𝓞 E))}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E V)}
  {ι : Type*} [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
  {T' : ∀ i, Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E (fiber V blk i))}
  (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)

/-- **Congruence subgroups over the fibres.** `x ∈ K(g)` over `O_V` exactly when each component
lies in `K(g_i)` over the integers of the fibre. -/
theorem mem_besselCongruenceSubgroup_iff_fibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (g : (CompletionsAt E V)ˣ) (x : unitaryGroupOf (splitGram ϱ T)) :
    x ∈ besselCongruenceSubgroup ϱ T
        (integers V) g ↔
      ∀ i, unitaryToFibers (map_restrictTo_splitGram hT') x i ∈ besselCongruenceSubgroup ϱ
        (T' i)
        (integers (fiber V blk i)) (unitsToFibers V blk g i) :=
  (mem_besselCongruenceSubgroup_iff_forall_piEquiv (e := fibersEquiv V blk hblk)
      (fun r i ↦ by simp) (fun i ↦ by simpa using hT' i)
      (𝒪 := integers V) (𝒪' := fun i ↦ integers (fiber V blk i))
      (fun r ↦ by simpa only [coe_fibersEquiv, toFibers_apply_eq_restrictTo] using
        mem_integers_iff_restrictTo_fibers hblk)
      (g := g) (g' := unitsToFibers V blk g) (fun i ↦ by simp) x).trans
    (forall_congr' fun i ↦ by
      rw [piEquiv_fibersEquiv_apply hblk _ _ (map_restrictTo_splitGram hT')])

/-- **The Bessel unipotent group over the fibres.** For a conjugation-invariant `blk`, `x` lies in
the Bessel unipotent group `U` over `E_V` exactly when each component of `x` under
`unitaryToFibers` lies in `U` over the fibre. -/
theorem mem_besselU_iff_fibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (x : unitaryGroupOf (splitGram ϱ T)) :
    x ∈ besselU ϱ T ↔
      ∀ i, unitaryToFibers (map_restrictTo_splitGram hT') x i ∈
        besselU ϱ (T' i) :=
  (mem_besselU_iff_forall_piEquiv (e := fibersEquiv V blk hblk)
      (fun r i ↦ by simp) (fun i ↦ by simpa using hT' i) x).trans
    (forall_congr' fun i ↦ by
      rw [piEquiv_fibersEquiv_apply hblk _ _ (map_restrictTo_splitGram hT')])

/-- The simple-root sum of a component is the restriction of the simple-root sum. -/
theorem besselSimpleRootSum_unitaryToFibers (x : unitaryGroupOf (splitGram ϱ T)) (i : ι) :
    besselSimpleRootSum (unitaryToFibers (map_restrictTo_splitGram hT') x i) =
      restrictTo (fiber_subset V blk i) (besselSimpleRootSum x) :=
  besselSimpleRootSum_eq_of_coe_eq_map (map_restrictTo_coe (map_restrictTo_splitGram hT') x i).symm

end NumberField.IsCMField.CompletionsAt

open IsDedekindDomain NumberField NumberField.IsCMField Matrix TauCeti
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {V : Finset (HeightOneSpectrum (𝓞 E))}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E V)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {blk : HeightOneSpectrum (𝓞 E) → ι}
  {T' : ∀ i, Matrix (κ ⊕ Unit) (κ ⊕ Unit) (CompletionsAt E (fiber V blk i))}

/-- **The finite Bessel function of a product.** Let `T` be a middle block over `E_V`, not
necessarily invertible, with restrictions `T' i` to the fibres of a conjugation-invariant `blk`, and
let the character `ψ` of `E_V` be the product of characters `ψ'ᵢ` of the fibres, all trivial on the
integers (so `ψ` is trivial on the integers). Then the finite Bessel function of level `g` over
`E_V` is the product of those of level `gᵢ` over the fibres, at the components. -/
theorem finiteBesselFunction_eq_prod_fibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (hT' : ∀ i, T.map (restrictTo (fiber_subset V blk i)) = T' i)
    {ψ : AddChar (CompletionsAt E V) Circle}
    {ψ' : ∀ i, AddChar (CompletionsAt E (fiber V blk i)) Circle}
    (hψ : ∀ y, ψ y = ∏ i, ψ' i (restrictTo (fiber_subset V blk i) y))
    (hψO' : ∀ i, ∀ y ∈ integers (fiber V blk i), ψ' i y = 1)
    (g : (CompletionsAt E V)ˣ) (x : unitaryGroupOf (splitGram ϱ T)) :
    finiteBesselFunction ϱ T ψ (integers V) g x =
      ∏ i, finiteBesselFunction ϱ (T' i)
        (ψ' i) (integers (fiber V blk i)) (unitsToFibers V blk g i)
        (unitaryToFibers (map_restrictTo_splitGram hT') x i) :=
  (finiteBesselFunction_eq_prod_piEquiv (e := fibersEquiv V blk hblk)
      (fun r i ↦ by simp) (fun i ↦ by simpa using hT' i)
      (𝒪 := integers V) (𝒪' := fun i ↦ integers (fiber V blk i))
      (fun r ↦ by simpa only [coe_fibersEquiv, toFibers_apply_eq_restrictTo] using
        mem_integers_iff_restrictTo_fibers hblk)
      (g := g) (g' := unitsToFibers V blk g) (fun i ↦ by simp)
      (fun r ↦ by simpa using hψ r) hψO' x).trans
    (Finset.prod_congr rfl fun i _ ↦ by
      rw [piEquiv_fibersEquiv_apply hblk _ _ (map_restrictTo_splitGram hT')])

end NumberField.IsCMField.CompletionsAt
