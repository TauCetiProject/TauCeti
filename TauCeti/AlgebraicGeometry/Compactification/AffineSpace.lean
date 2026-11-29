/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.AlgebraicGeometry.Compactification.BaseChange
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure

/-!
# Compactifying affine space

Finite-dimensional affine space over any scheme is compactifiable by base change of an
arbitrary affine compactification over the integers.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace AffineSpace

/-- The projection from finite-dimensional affine space over any scheme is compactifiable. -/
theorem nonempty_compactification_over (ι : Type u) [Finite ι] (S : Scheme.{u}) :
    Nonempty (TauCeti.Compactification (𝔸(ι; S) ↘ S)) := by
  let S₀ := Spec (.of (ULift.{u} ℤ))
  let g : S ⟶ S₀ := specULiftZIsTerminal.from S
  let p : 𝔸(ι; S₀) ⟶ S₀ := 𝔸(ι; S₀) ↘ S₀
  have : Smooth p := (smoothOfRelativeDimension ι S₀).smooth
  obtain ⟨C⟩ := (inferInstance : Nonempty (TauCeti.Compactification p))
  let h := isPullback_map (n := ι) g
  exact ⟨(C.baseChange g).precomp h.isoPullback.hom h.isoPullback_hom_snd⟩

end AffineSpace

end AlgebraicGeometry
