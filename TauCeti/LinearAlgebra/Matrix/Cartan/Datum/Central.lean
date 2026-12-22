/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import TauCeti.LinearAlgebra.PerfectPairing.Saturation

/-!
# The central coweights of a Cartan datum

Let `D` be a Cartan datum on lattices `(X, Y)`. The **central coweights** of `D` are the `y ∈ Y`
with `⟨αᵢ, y⟩ = 0` for every `i`. They form a lattice `Z`, the cocharacter lattice of the connected
centre of the corresponding reductive group.

Suppose that there are finitely many simple roots. Then `Z` is a direct summand of `Y`, because the
values of the roots embed `Y / Z` in `ℤ^ι`; no finiteness of `X` or `Y` is needed. So the
restriction `X → Z^∨ = Hom(Z, ℤ)` is surjective, and its kernel consists of the weights with a
nonzero multiple in the root lattice. The Cartan matrix may be singular.

## Main definitions

* `TauCeti.CartanDatum.centralCoweights`: the coweights on which every root vanishes.
* `TauCeti.CartanDatum.restrictCentral`: the restriction of weights to the central coweights.

## Main results

* `TauCeti.CartanDatum.restrictCentral_surjective` and
  `TauCeti.CartanDatum.restrictCentral_eq_zero_iff`: the image and the kernel of `X → Z^∨`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §19.d and Appendix C.
-/

public section

open Function Module

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The **central coweights** of a Cartan datum: the coweights on which every simple root
vanishes. -/
def centralCoweights : Submodule ℤ Y := ⨅ i, LinearMap.ker (D.pairing (D.root i))

@[simp]
lemma mem_centralCoweights {y : Y} :
    y ∈ D.centralCoweights ↔ ∀ i, D.pairing (D.root i) y = 0 := by
  simp [centralCoweights]

/-- The restriction of a weight to the central coweights. -/
def restrictCentral : X →ₗ[ℤ] Dual ℤ D.centralCoweights :=
  D.centralCoweights.dualRestrict ∘ₗ D.pairing

@[simp]
lemma restrictCentral_apply (x : X) (z : D.centralCoweights) :
    D.restrictCentral x z = D.pairing x z := (rfl)

/-- The simple roots vanish on the central coweights. -/
@[simp]
lemma restrictCentral_root (i : ι) : D.restrictCentral (D.root i) = 0 := by
  ext z
  simpa using D.mem_centralCoweights.mp z.property i

section Finite

variable [Finite ι]

/-- **The central coweights are a direct summand of the coweights**: the quotient embeds in `ℤ^ι` by
the values of the simple roots, so it is free. -/
theorem exists_comp_subtype_centralCoweights_eq_id :
    ∃ s : Y →ₗ[ℤ] D.centralCoweights, s ∘ₗ D.centralCoweights.subtype = .id := by
  let f : Y →ₗ[ℤ] ι → ℤ := LinearMap.pi fun i ↦ D.pairing (D.root i)
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hg' (y : Y) : f (g (f.rangeRestrict y)) = f y :=
    congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict y))
  refine ⟨(LinearMap.id - g ∘ₗ f.rangeRestrict).codRestrict _ fun y ↦
    D.mem_centralCoweights.mpr fun i ↦ ?_, LinearMap.ext fun z ↦ Subtype.ext ?_⟩
  · have h : f.rangeRestrict (z : Y) = 0 :=
      Subtype.ext (funext (D.mem_centralCoweights.mp z.property))
    simp [h]
  · have h : D.pairing (D.root i) (g (f.rangeRestrict y)) = D.pairing (D.root i) y :=
      congrFun (hg' y) i
    simp [h]

/-- **The lattice of central coweights is reflexive**, as a direct summand of `Y`. -/
instance isReflexive_centralCoweights : IsReflexive ℤ D.centralCoweights :=
  have : IsReflexive ℤ Y := .of_isPerfPair D.pairing.flip
  have ⟨_, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  .of_split _ _ hs

/-- **Every functional on the central coweights is the restriction of a weight.** -/
theorem restrictCentral_surjective : Surjective D.restrictCentral := fun φ ↦ by
  obtain ⟨s, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left D.pairing).surjective (φ ∘ₗ s)
  refine ⟨x, LinearMap.ext fun z ↦ ?_⟩
  rw [restrictCentral_apply, hx]
  exact congrArg φ (LinearMap.congr_fun hs z)

/-- **The kernel of `X → Z^∨`**: a weight vanishes on the central coweights exactly when a nonzero
multiple of it is in the root lattice. The Cartan matrix may be singular. -/
theorem restrictCentral_eq_zero_iff {x : X} :
    D.restrictCentral x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (Set.range D.root) := by
  constructor
  · intro hx
    exact LinearMap.exists_smul_mem_span_range_of_forall_eq_zero
      (LinearMap.IsPerfPair.bijective_left D.pairing).injective fun y hy ↦
        LinearMap.congr_fun hx ⟨y, D.mem_centralCoweights.mpr hy⟩
  · rintro ⟨m, hm, hmx⟩
    have hle : Submodule.span ℤ (Set.range D.root) ≤ LinearMap.ker D.restrictCentral :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
    ext z
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp (hle hmx)) z
    rw [map_smul, LinearMap.smul_apply, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h).resolve_left hm

end Finite

end TauCeti.CartanDatum
