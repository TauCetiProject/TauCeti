/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.TorAmplitude
public import TauCeti.Examples.Algebra.Homology.UnboundedFlat
import Mathlib.Algebra.Prime.Lemmas

/-!
# `ℤ/2` does not have finite Tor amplitude over `ℤ/4`

The `ℤ/4`-module `ℤ/2` (`TauCeti.UnboundedFlat.residue`) is the kernel and the cokernel of
multiplication by `2` on `ℤ/4`, so there is a short exact sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. As `2`
is not a square, `ℤ/2` does not have finite Tor amplitude, although it is finitely generated.

## Main results

* `TauCeti.Examples.not_finiteTorAmplitude_residue`: `ℤ/2` does not have finite Tor amplitude over
  `ℤ/4`.
-/

public section

open CategoryTheory DerivedCategory TauCeti.UnboundedFlat

universe w

namespace TauCeti.Examples

attribute [local instance] residueAlgebra

/-- The `ℤ/4`-module `ℤ/2`, placed in degree `0`, does not have finite Tor amplitude: it is the
kernel and the cokernel of multiplication by `2` on `ℤ/4`. -/
theorem not_finiteTorAmplitude_residue [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    ¬ finiteTorAmplitude (ModuleCat.{0} (ZMod 4)) ((singleFunctor _ 0).obj residue) := by
  let f : ZMod 2 →ₗ[ZMod 4] ZMod 4 :=
    { toFun := ![0, 2], map_add' := by decide, map_smul' := by decide }
  let g : ZMod 4 →ₗ[ZMod 4] ZMod 2 := Algebra.linearMap (ZMod 4) (ZMod 2)
  have hf : Function.Injective f := by decide
  have hg : Function.Surjective g := by decide
  have hfg : Function.Exact f g := by unfold Function.Exact; decide
  refine ModuleCat.not_finiteTorAmplitude_of_shortExact (f := ModuleCat.ofHom f)
    (g := ModuleCat.ofHom g) (w := ?_) (by simpa using Nat.prime_two.prime.not_isSquare) ?_
  · ext x
    exact (hfg _).2 ⟨x, rfl⟩
  · exact ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hfg)
      ((ModuleCat.mono_iff_injective _).2 hf) ((ModuleCat.epi_iff_surjective _).2 hg)

end TauCeti.Examples
