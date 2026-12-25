/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.LocalUnits

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity

/-!
# Steps of prime degree between CM fields

A *step* `E' / E` with character `μ` is the unit of the inductive base change in prime degree
between definite unitary groups: `E` is a CM field containing a primitive `5040`-th root of unity,
`E'` is Galois over `E` of prime degree, some integer of `E'` has trace `1` to `E`, and `μ` is a
character of the finite ideles of `E`, with open kernel and trivial on `Eˣ`, such that
`μ (z · star z) = 1` exactly when `z` lies in `Eˣ · N_{E'/E}(𝔸_{E',f}ˣ)`. In use `E'` is a CM field
too, and `μ` takes values in `ℂˣ`; the definition allows any `E'` and any commutative group `M`.

The finite ideles of `E'` whose norm to `E` is killed by `μ` form the subgroup
`TauCeti.NumberField.IsCMField.kerCompNorm E E' μ`. For a step it is open and closed and contains
the principal ideles of `E'`.

## Main definitions

* `TauCeti.NumberField.IsCMField.IsStep`: `E' / E` is a step with character `μ`.
* `TauCeti.NumberField.IsCMField.kerCompNorm`: the finite ideles of `E'` whose norm is killed by
  `μ`.

## Main results

* `TauCeti.NumberField.IsCMField.unitsOfAdicCompletion_mem_kerCompNorm`: a finite idele of `E'`
  concentrated at one place lies in `kerCompNorm E E' μ` when `μ` is trivial on the local units at
  the place below.
* `TauCeti.NumberField.IsCMField.IsStep.prime_finrank`: the degree of a step is prime.
* `TauCeti.NumberField.IsCMField.IsStep.isOpen_kerCompNorm`,
  `TauCeti.NumberField.IsCMField.IsStep.isClosed_kerCompNorm`: `kerCompNorm E E' μ` is open and
  closed.
* `TauCeti.NumberField.IsCMField.IsStep.unitEmbedding_mem_kerCompNorm`: it contains the principal
  ideles.
* `TauCeti.NumberField.IsCMField.IsStep.apply_unitsMap_finiteAdeleNorm_mul_star_eq_one`:
  `μ (N y · star (N y)) = 1` for every finite idele `y` of `E'`.

## References

Adapted from `New.IsStep`, `New.kerCompNorm` and `New.IsStep.isClopen_kerCompNorm` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `μ`
takes values in `ℂˣ`; here in any commutative group. There `E'` is also a CM field; here it need
not be, since no condition involves the conjugation of `E'`, and in use it is.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.NumberField.IsCMField

variable (E E' : Type*) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [Algebra E E'] {M : Type*} [CommGroup M]

/-- **Steps.** `E' / E` is a *step* with character `μ` of the finite ideles of `E`: `E` contains a
primitive `5040`-th root of unity, `E' / E` is Galois of prime degree, `μ` has open kernel and is
trivial on `Eˣ`, `μ (z · star z) = 1` exactly when `z ∈ Eˣ · N_{E'/E}(𝔸_{E',f}ˣ)`, and some
integer of `E'` has trace `1` to `E`. -/
class IsStep (μ : (𝔸ᶠ[E])ˣ →* M) : Prop extends HasEnoughRootsOfUnity E 5040, IsGalois E E',
    Fact (Module.finrank E E').Prime where
  /-- The kernel of `μ` is open. -/
  isOpen_ker : IsOpen (μ.ker : Set (𝔸ᶠ[E])ˣ)
  /-- `μ` is trivial on the principal ideles. -/
  apply_unitEmbedding_eq_one (x : Eˣ) : μ (FiniteAdeleRing.unitEmbedding (𝓞 E) E x) = 1
  /-- `μ (z · star z) = 1` exactly when `z` is a principal idele times a norm from `E'`. -/
  apply_mul_star_eq_one_iff (z : (𝔸ᶠ[E])ˣ) :
    μ (z * star z) = 1 ↔ ∃ (x : Eˣ) (y : (𝔸ᶠ[E'])ˣ),
      z = FiniteAdeleRing.unitEmbedding (𝓞 E) E x * Units.map (finiteAdeleNorm E E') y
  /-- Some integer of `E'` has trace `1` to `E`. -/
  exists_trace_eq_one : ∃ c : 𝓞 E', Algebra.trace E E' c = 1

/-- The finite ideles of `E'` whose norm to `E` is killed by `μ`. -/
def kerCompNorm (μ : (𝔸ᶠ[E])ˣ →* M) : Subgroup (𝔸ᶠ[E'])ˣ :=
  (μ.comp (Units.map (finiteAdeleNorm E E'))).ker

variable {E E'} {μ : (𝔸ᶠ[E])ˣ →* M}

omit [IsCMField E] in
@[simp]
theorem mem_kerCompNorm {y : (𝔸ᶠ[E'])ˣ} :
    y ∈ kerCompNorm E E' μ ↔ μ (Units.map (finiteAdeleNorm E E') y) = 1 :=
  Iff.rfl

omit [IsCMField E] in
/-- A finite idele of `E'` concentrated at the place `u` lies in `kerCompNorm E E' μ` when `μ` is
trivial on the local units at the place below `u`. -/
theorem unitsOfAdicCompletion_mem_kerCompNorm {u : HeightOneSpectrum (𝓞 E')}
    (hμ : ∀ x, μ (FiniteAdeleRing.unitsOfAdicCompletion E (u.under (𝓞 E)) x) = 1)
    (x : (u.adicCompletion E')ˣ) :
    FiniteAdeleRing.unitsOfAdicCompletion E' u x ∈ kerCompNorm E E' μ := by
  obtain ⟨y, hy⟩ := unitsMap_finiteAdeleNorm_unitsOfAdicCompletion_mem_range (K := E) u x
  rw [mem_kerCompNorm, ← hy, hμ]

namespace IsStep

variable (E') in
/-- The degree of a step is prime. -/
theorem prime_finrank (μ : (𝔸ᶠ[E])ˣ →* M) [IsStep E E' μ] : (Module.finrank E E').Prime :=
  Fact.out

variable [IsStep E E' μ]

include μ

/-- For a step, `kerCompNorm E E' μ` is open. -/
theorem isOpen_kerCompNorm : IsOpen (kerCompNorm E E' μ : Set (𝔸ᶠ[E'])ˣ) := by
  rw [kerCompNorm, ← MonoidHom.comap_ker, Subgroup.coe_comap]
  exact (IsStep.isOpen_ker (E' := E')).preimage
    ((continuous_finiteAdeleNorm E E').units_map (finiteAdeleNorm E E'))

/-- For a step, `kerCompNorm E E' μ` is closed. -/
theorem isClosed_kerCompNorm : IsClosed (kerCompNorm E E' μ : Set (𝔸ᶠ[E'])ˣ) :=
  (kerCompNorm E E' μ).isClosed_of_isOpen (isOpen_kerCompNorm (μ := μ))

/-- For a step, `kerCompNorm E E' μ` contains the principal ideles of `E'`. -/
theorem unitEmbedding_mem_kerCompNorm (x : E'ˣ) :
    FiniteAdeleRing.unitEmbedding (𝓞 E') E' x ∈ kerCompNorm E E' μ := by
  rw [mem_kerCompNorm, unitsMap_finiteAdeleNorm_unitEmbedding]
  exact apply_unitEmbedding_eq_one (E' := E') _

/-- For a step, `μ (N y · star (N y)) = 1` for every finite idele `y` of `E'`. -/
theorem apply_unitsMap_finiteAdeleNorm_mul_star_eq_one (y : (𝔸ᶠ[E'])ˣ) :
    μ (Units.map (finiteAdeleNorm E E') y * star (Units.map (finiteAdeleNorm E E') y)) = 1 :=
  (apply_mul_star_eq_one_iff (E' := E') _).mpr ⟨1, y, by simp⟩

end IsStep

end TauCeti.NumberField.IsCMField
