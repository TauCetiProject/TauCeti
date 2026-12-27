/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Character

/-!
# The character of a split torus attached to a parameter

Let `T` be the split torus over a nonarchimedean local field `K` with coordinates indexed by a
finite set `σ`, so that `T(K) = (Kˣ)^σ`. The dual torus `T̂` is again a split torus with coordinates
indexed by `σ`. A homomorphism `φ : W_K → T̂(E)` with open kernel, for a field `E`, has components
`φ_i : W_K → Eˣ`, each of which corresponds by local class field theory to a smooth character
`χ_i = comapWeilArtinMap φ_i` of `Kˣ`. The character of `T(K)` attached to `φ` is
`χ(t) = ∏ i, χ_i(t_i)`.

## Main definitions

* `TauCeti.ClassFieldTheory.splitTorusComponent`: the components of a parameter with values in the
  dual torus.
* `TauCeti.ClassFieldTheory.splitTorusCharacter`: the character of `T(K)` attached to a parameter
  with values in the dual torus.

## Main results

* `TauCeti.ClassFieldTheory.splitTorusCharacter_apply`,
  `TauCeti.ClassFieldTheory.splitTorusCharacter_mulSingle`: its values, at any point and on one
  coordinate subgroup `Kˣ` of `T(K)`.
-/

public section

noncomputable section

open WithConv

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {σ : Type*} {k E : Type*} [Field k] [Field E] [Algebra k E]
  (φ : WeilGroup K →* WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] E))
  (hφ : IsOpen (φ.ker : Set (WeilGroup K)))

/-- The `i`-th component of a parameter with values in a split torus, a smooth character of the
Weil group. -/
def splitTorusComponent (i : σ) : openKerHom (WeilGroup K) Eˣ :=
  ⟨((Pi.evalMonoidHom _ i).comp SplitTorus.pointsMulEquiv.toMonoidHom).comp φ,
    mem_openKerHom.mpr <| Subgroup.isOpen_mono (fun w hw ↦ by simp [MonoidHom.mem_ker.mp hw]) hφ⟩

@[simp]
theorem splitTorusComponent_apply (i : σ) (w : WeilGroup K) :
    (splitTorusComponent φ hφ i).val w = SplitTorus.pointsMulEquiv (φ w) i :=
  (rfl)

variable [Fintype σ]

/-- **The character of a split torus attached to a parameter.** For the split torus `T` with
coordinates indexed by `σ`, the parameter `φ : W_K → T̂(E)` gives the character
`χ(t) = ∏ i, χ_i(t_i)` of `T(K)`, where `χ_i` is the character of `Kˣ` corresponding to the `i`-th
component of `φ` by local class field theory. -/
def splitTorusCharacter :
    WithConv (MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) →ₐ[K] K) →* Eˣ :=
  (∏ i, (comapWeilArtinMap (splitTorusComponent φ hφ i)).val.comp (Pi.evalMonoidHom _ i)).comp
    SplitTorus.pointsMulEquiv.toMonoidHom

@[simp]
theorem splitTorusCharacter_apply
    (t : WithConv (MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) →ₐ[K] K)) :
    splitTorusCharacter φ hφ t =
      ∏ i, (comapWeilArtinMap (splitTorusComponent φ hφ i)).val
        (SplitTorus.pointsMulEquiv t i) := by
  simp [splitTorusCharacter]

/-- On the `i`-th coordinate subgroup `Kˣ` of `T(K)`, the character attached to `φ` is the character
of `Kˣ` corresponding to the `i`-th component of `φ`. -/
theorem splitTorusCharacter_mulSingle [DecidableEq σ] (i : σ) (x : Kˣ) :
    splitTorusCharacter φ hφ (SplitTorus.pointsMulEquiv.symm (Pi.mulSingle i x)) =
      (comapWeilArtinMap (splitTorusComponent φ hφ i)).val x := by
  rw [splitTorusCharacter_apply, MulEquiv.apply_symm_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end TauCeti.ClassFieldTheory
