/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# Line preservation in projective space

`Projectivization.PreservesLines` expresses preservation and reflection of incidence with
the span of two projective points. `Projectivization.preservesLines_map` proves this property
for the projective map of an injective semilinear map over a surjective scalar homomorphism.
The equivalence `LinearEquiv.mapProjectivization` supplies bijectivity and the composition
and inverse laws when the inducing semilinear map is an equivalence.

This file also records that line-preserving maps are closed under identity, composition, and
inverses of bijections, that every line-preserving map is injective, and that it preserves and
reflects collinearity of triples.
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

omit L W [DivisionRing L] [AddCommGroup W] [Module L W] in
/-- The identity map on a projective space preserves lines. -/
@[simp]
theorem preservesLines_id :
    PreservesLines (id : Projectivization K V → Projectivization K V) :=
  fun _ _ _ ↦ Iff.rfl

/-- A composition of line-preserving maps preserves lines. -/
theorem PreservesLines.comp {M U : Type*} [DivisionRing M] [AddCommGroup U] [Module M U]
    {g : Projectivization L W → Projectivization M U}
    {f : Projectivization K V → Projectivization L W}
    (hg : PreservesLines g) (hf : PreservesLines f) : PreservesLines (g ∘ f) :=
  fun x y z ↦ (hf x y z).trans (hg (f x) (f y) (f z))

/-- The inverse of a line-preserving bijection preserves lines. -/
theorem PreservesLines.symm {f : Projectivization K V ≃ Projectivization L W}
    (hf : PreservesLines f) : PreservesLines f.symm := fun x y z ↦ by
  simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y) (f.symm z)).symm

/-- The inverse of a bijection preserves lines exactly when the bijection itself does. -/
@[simp]
theorem preservesLines_symm {f : Projectivization K V ≃ Projectivization L W} :
    PreservesLines f.symm ↔ PreservesLines f :=
  ⟨fun h ↦ by simpa only [Equiv.symm_symm] using h.symm, PreservesLines.symm⟩

/-- Every line-preserving map of projective spaces is injective. -/
theorem PreservesLines.injective {f : Projectivization K V → Projectivization L W}
    (hf : PreservesLines f) : Function.Injective f := fun x y hxy ↦ by
  have h := hf y y x
  simp only [Set.pair_eq_singleton, rep_mem_span_rep_iff] at h
  exact h.2 hxy

/-- A line-preserving map preserves and reflects collinearity of triples. -/
theorem PreservesLines.isCollinear_triple_iff {f : Projectivization K V → Projectivization L W}
    (hf : PreservesLines f) (x y z : Projectivization K V) :
    IsCollinear {f x, f y, f z} ↔ IsCollinear {x, y, z} := by
  by_cases hxy : x = y
  · subst hxy
    simp [isCollinear_pair]
  rw [isCollinear_triple_iff_submodule_le_sup (hf.injective.ne hxy),
    isCollinear_triple_iff_submodule_le_sup hxy]
  exact ((preservesLines_iff.1 hf) x y z).symm

end Projectivization
