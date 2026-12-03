/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Line preservation in projective space

`Projectivization.PreservesLines` expresses preservation and reflection of incidence with
the span of two projective points. `Projectivization.preservesLines_map` proves this property
for the projective map of an injective semilinear map over a surjective scalar homomorphism.
The equivalence `LinearEquiv.mapProjectivization` supplies bijectivity and the composition
and inverse laws when the inducing semilinear map is an equivalence.
-/

public section

namespace Projectivization

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- A map `f` preserves lines if it preserves and reflects membership in the span of two
projective points, including when those two points coincide. -/
def PreservesLines (f : Projectivization K V → Projectivization L W) : Prop :=
  ∀ x y z, z.rep ∈ Submodule.span K {x.rep, y.rep} ↔
    (f z).rep ∈ Submodule.span L {(f x).rep, (f y).rep}

/-- Membership in the span of representatives is the incidence formula for line preservation.
This is not a simp lemma: simp uses the representative-free form `PreservesLines_iff`. -/
theorem PreservesLines_rep_iff {f : Projectivization K V → Projectivization L W} :
    PreservesLines f ↔ ∀ x y z, z.rep ∈ Submodule.span K {x.rep, y.rep} ↔
      (f z).rep ∈ Submodule.span L {(f x).rep, (f y).rep} := Iff.rfl

/-- Line preservation of `f` can be tested using inclusions of the one-dimensional
submodules, without choosing representatives. -/
@[simp]
theorem PreservesLines_iff {f : Projectivization K V → Projectivization L W} :
    PreservesLines f ↔ ∀ x y z, z.submodule ≤ x.submodule ⊔ y.submodule ↔
      (f z).submodule ≤ (f x).submodule ⊔ (f y).submodule := by
  rw [PreservesLines_rep_iff]
  constructor <;> intro h x y z <;>
    simpa only [← Set.singleton_union, Submodule.span_union,
      ← Submodule.span_singleton_le_iff_mem, ← submodule_eq] using h x y z

/-- The projective map induced by an injective semilinear map `f` over a surjective
scalar homomorphism `σ` preserves lines. -/
theorem preservesLines_map {σ : K →+* L} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) : PreservesLines (map f hf) := by
  rw [PreservesLines_iff]
  intro x y z
  have hmap :
      z.submodule.map f ≤ (x.submodule ⊔ y.submodule).map f ↔
        z.submodule ≤ x.submodule ⊔ y.submodule :=
    Submodule.map_le_map_iff_of_injective hf _ _
  simpa only [submodule_map, Submodule.map_sup] using hmap.symm

/-- The projective equivalence induced by a semilinear equivalence preserves lines. -/
theorem preservesLines_mapProjectivization {σ : K →+* L} {σi : L →+* K}
    [RingHomInvPair σ σi] [RingHomInvPair σi σ]
    (e : V ≃ₛₗ[σ] W) : PreservesLines e.mapProjectivization := by
  rw [PreservesLines_iff]
  simpa only [LinearEquiv.mapProjectivization_apply] using
    PreservesLines_iff.mp (preservesLines_map (e : V →ₛₗ[σ] W) e.injective)

end Projectivization
