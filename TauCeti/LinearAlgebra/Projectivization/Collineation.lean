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

/-- The representative of `z` lies in the span of the representatives of `x` and `y`
exactly when its projective submodule lies in their supremum. -/
theorem rep_mem_span_pair_iff_submodule_le (x y z : Projectivization K V) :
    z.rep ∈ Submodule.span K {x.rep, y.rep} ↔ z.submodule ≤ x.submodule ⊔ y.submodule := by
  -- Turn both spans into submodule expressions before replacing the singleton spans.
  rw [← Set.singleton_union, Submodule.span_union, ← Submodule.span_singleton_le_iff_mem]
  simp only [← submodule_eq]

/-- Line preservation of `f` can be tested using inclusions of the one-dimensional
submodules, without choosing representatives. This is not a simp lemma so that
simp leaves the named predicate `PreservesLines` intact. -/
theorem preservesLines_iff {f : Projectivization K V → Projectivization L W} :
    PreservesLines f ↔ ∀ x y z, z.submodule ≤ x.submodule ⊔ y.submodule ↔
      (f z).submodule ≤ (f x).submodule ⊔ (f y).submodule := by
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    iff_congr (rep_mem_span_pair_iff_submodule_le x y z)
      (rep_mem_span_pair_iff_submodule_le (f x) (f y) (f z))

/-- The projective map induced by an injective semilinear map `f` over a surjective
scalar homomorphism `σ` preserves lines. -/
theorem preservesLines_map {σ : K →+* L} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) : PreservesLines (map f hf) := by
  rw [preservesLines_iff]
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
  rw [funext (LinearEquiv.mapProjectivization_apply e)]
  exact preservesLines_map (e : V →ₛₗ[σ] W) e.injective

end Projectivization
