/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.CompletedGroup.Basic

/-!
# Maps of completed groups

A compatible family of homomorphisms from a reindexed group tower to another tower induces a
homomorphism of completed groups. The reindexing is any monotone map of natural
numbers; it need not be cofinal. Projection computes the map at its prescribed
cutoff, and the resulting homomorphism respects identity and composition.

Enlarging the source cutoffs and precomposing with the tower transitions leaves
the completed map unchanged. In particular, maps inverse to one another up to
such transitions give an equivalence of completed groups. This permits comparison
of completions formed using different but cofinal filtrations.
In particular, `TauCeti.CompletedGroup.congr` sends a compatible family of isomorphisms
between two towers to an equivalence of their completions, computed by the isomorphism at
each projection.

The construction uses `CompletedGroup.lift`, the compatible-family universal
property of the subgroup obtained from Mathlib's `GrpCat.sectionsSubgroup`.
A tower map is given by its components and their compatibility with transitions,
`TauCeti.CompletedGroup.IsCompatible`, rather than by a natural transformation of functors to
`GrpCat`, so the two towers may take values in groups of different universes.

Adapted from `yuma-mizuno-lean/Mei`, commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`,
`Mei/GroupTheory/CompletedGroup/Map.lean` (Apache 2.0).
-/

public section

open CategoryTheory Opposite

universe u v w

namespace TauCeti.CompletedGroup

variable {F : ℕᵒᵖ ⥤ GrpCat.{u}} {G : ℕᵒᵖ ⥤ GrpCat.{v}} {H : ℕᵒᵖ ⥤ GrpCat.{w}}

variable (F G) in
/-- A family of homomorphisms from the tower `F` reindexed along `ρ` to the tower `G` is
compatible if it commutes with the transitions of the two towers. -/
def IsCompatible (ρ : ℕ →o ℕ) (f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)) : Prop :=
  ∀ (k l : ℕ) (h : k ≤ l) (x : F.obj (op (ρ l))),
    G.map (homOfLE h).op (f l x) = f k (F.map (homOfLE (ρ.monotone h)).op x)

/-- A family is compatible exactly when it commutes with the transitions of the two towers. -/
theorem isCompatible_iff {ρ : ℕ →o ℕ} {f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)} :
    IsCompatible F G ρ f ↔ ∀ (k l : ℕ) (h : k ≤ l) (x : F.obj (op (ρ l))),
      G.map (homOfLE h).op (f l x) = f k (F.map (homOfLE (ρ.monotone h)).op x) :=
  Iff.rfl

variable (F) in
/-- The identity family with unchanged cutoffs is compatible. -/
theorem IsCompatible.id : IsCompatible F F OrderHom.id fun k => MonoidHom.id (F.obj (op k)) :=
  fun _ _ _ _ => rfl

/-- Composing compatible families composes their reindexings in the order `ρ ∘ μ`. -/
theorem IsCompatible.comp {ρ μ : ℕ →o ℕ} {f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)}
    {g : ∀ k, G.obj (op (μ k)) →* H.obj (op k)} (hf : IsCompatible F G ρ f)
    (hg : IsCompatible G H μ g) :
    IsCompatible F H (ρ.comp μ) (fun k => (g k).comp (f (μ k))) :=
  fun k l h x => (hg k l h _).trans (congrArg (g k) (hf _ _ (μ.monotone h) x))

/-- The inverses of a compatible family of isomorphisms are compatible. -/
theorem IsCompatible.symm {e : ∀ k, F.obj (op k) ≃* G.obj (op k)}
    (he : IsCompatible F G OrderHom.id fun k => (e k).toMonoidHom) :
    IsCompatible G F OrderHom.id fun k => (e k).symm.toMonoidHom := by
  intro k l h x
  exact (MulEquiv.eq_symm_apply _).2
    ((he k l h _).symm.trans (congrArg _ ((e l).apply_symm_apply x)))

section Map

variable (ρ : ℕ →o ℕ) (f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)) (hf : IsCompatible F G ρ f)

/-- The homomorphism of completed groups induced by a compatible family of homomorphisms
from a reindexed tower. -/
def map : completedGroup F →* completedGroup G :=
  lift (fun k => (f k).comp (projection (ρ k))) (by
    intro k l h
    ext x
    exact (hf k l h _).trans (congrArg (f k) (map_projection _ _ (ρ.monotone h) x)))

/-- The order-`k` component uses only the source component at order `ρ k`. -/
@[simp]
theorem projection_map (k : ℕ) (x : completedGroup F) :
    projection k (map ρ f hf x) = f k (projection (ρ k) x) :=
  projection_lift _ _ k x

/-- The projection formula uniquely characterizes the induced homomorphism. -/
theorem map_unique (g : completedGroup F →* completedGroup G)
    (hg : ∀ k, (projection k).comp g = (f k).comp (projection (ρ k))) : g = map ρ f hf :=
  lift_unique _ _ g hg

/-- Any finer source projection computes the same target component. -/
theorem projection_map_of_le (k n : ℕ) (h : ρ k ≤ n) (x : completedGroup F) :
    projection k (map ρ f hf x) = f k (F.map (homOfLE h).op (projection n x)) := by
  rw [map_projection, projection_map]

/-- The induced homomorphism satisfies the same cutoff estimate on degree filtrations. -/
theorem map_mem_degreeFiltration (k : ℕ) {x : completedGroup F}
    (hx : x ∈ degreeFiltration F (ρ k + 1)) :
    map ρ f hf x ∈ degreeFiltration G (k + 1) := by
  simp only [degreeFiltration_succ, MonoidHom.mem_ker] at hx ⊢
  simp [hx]

end Map

/-- The identity family with unchanged cutoffs induces the identity. -/
@[simp]
theorem map_id : map (F := F) (OrderHom.id : ℕ →o ℕ) (fun k => MonoidHom.id (F.obj (op k)))
    (IsCompatible.id F) = MonoidHom.id _ := by
  ext x k
  exact projection_map (F := F) (G := F) OrderHom.id _ _ k x

/-- Successive maps compose their source cutoffs in the order `ρ ∘ μ`. -/
theorem map_comp (ρ μ : ℕ →o ℕ) (f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k))
    (hf : IsCompatible F G ρ f) (g : ∀ k, G.obj (op (μ k)) →* H.obj (op k))
    (hg : IsCompatible G H μ g) :
    map (ρ.comp μ) (fun k => (g k).comp (f (μ k))) (hf.comp hg) =
      (map μ g hg).comp (map ρ f hf) := by
  ext x k
  simp only [MonoidHom.comp_apply, projection_map]
  -- `simp` cannot rewrite the cutoff `(ρ.comp μ) k` inside `projection`, whose type depends on
  -- it; the two cutoffs agree by definition of `OrderHom.comp`.
  rfl

section Comparison

variable (ρ μ : ℕ →o ℕ) (f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)) (hf : IsCompatible F G ρ f)

/-- Compare two tower maps by evaluating both at a common finer source cutoff.
The common cutoff can be chosen separately for each target order. -/
theorem map_eq (g : ∀ k, F.obj (op (μ k)) →* G.obj (op k))
    (hg : IsCompatible F G μ g)
    (hfg : ∀ k, ∃ n, ∃ (hρ : ρ k ≤ n) (hμ : μ k ≤ n), ∀ x : F.obj (op n),
      f k (F.map (homOfLE hρ).op x) = g k (F.map (homOfLE hμ).op x)) :
    map ρ f hf = map μ g hg := by
  ext x k
  obtain ⟨n, hρ, hμ, h⟩ := hfg k
  rw [projection_map_of_le ρ f hf k n hρ, projection_map_of_le μ g hg k n hμ, h]

/-- Enlarging a cutoff and precomposing with transitions does not change the map. -/
theorem map_eq_of_le (h : ρ ≤ μ) (g : ∀ k, F.obj (op (μ k)) →* G.obj (op k))
    (hg : IsCompatible F G μ g)
    (hfg : ∀ k x, f k (F.map (homOfLE (h k)).op x) = g k x) :
    map ρ f hf = map μ g hg := by
  ext x k
  rw [projection_map_of_le ρ f hf k (μ k) (h k), projection_map, hfg]

/-- A tower map agreeing with identity after passage to finer cutoffs induces identity. -/
theorem map_eq_id (f : ∀ k, F.obj (op (ρ k)) →* F.obj (op k))
    (hf : IsCompatible F F ρ f)
    (hid : ∀ k, ∃ n, ∃ (hρ : ρ k ≤ n) (hk : k ≤ n), ∀ x : F.obj (op n),
      f k (F.map (homOfLE hρ).op x) = F.map (homOfLE hk).op x) :
    map ρ f hf = MonoidHom.id _ := by
  rw [← map_id (F := F)]
  exact map_eq ρ OrderHom.id f hf _ _ hid

/-- Inverse tower comparisons after passage to finer cutoffs give inverse completed maps.
No surjectivity hypothesis on either tower is needed. -/
theorem map_leftInverse (g : ∀ k, G.obj (op (μ k)) →* F.obj (op k))
    (hg : IsCompatible G F μ g)
    (hgf : ∀ k, ∃ n, ∃ (hρ : ρ (μ k) ≤ n) (hk : k ≤ n), ∀ x : F.obj (op n),
      g k (f (μ k) (F.map (homOfLE hρ).op x)) = F.map (homOfLE hk).op x) :
    Function.LeftInverse (map μ g hg) (map ρ f hf) := by
  have hm := map_eq_id (ρ.comp μ) (fun k => (g k).comp (f (μ k))) (hf.comp hg) hgf
  intro x
  exact DFunLike.congr_fun ((map_comp ρ μ f hf g hg).symm.trans hm) x

end Comparison

section Equiv

variable (ρ μ : ℕ →o ℕ) (f : ∀ k, F.obj (op (ρ k)) →* G.obj (op k)) (hf : IsCompatible F G ρ f)
  (g : ∀ k, G.obj (op (μ k)) →* F.obj (op k))
  (hg : IsCompatible G F μ g)
  (hgf : ∀ k, ∃ n, ∃ (hρ : ρ (μ k) ≤ n) (hk : k ≤ n), ∀ x : F.obj (op n),
    g k (f (μ k) (F.map (homOfLE hρ).op x)) = F.map (homOfLE hk).op x)
  (hfg : ∀ k, ∃ n, ∃ (hμ : μ (ρ k) ≤ n) (hk : k ≤ n), ∀ x : G.obj (op n),
    f k (g (ρ k) (G.map (homOfLE hμ).op x)) = G.map (homOfLE hk).op x)

/-- Comparisons inverse after passage to finer cutoffs identify the two completions. -/
def mapEquiv : completedGroup F ≃* completedGroup G :=
  { map ρ f hf with
    invFun := map μ g hg
    left_inv := map_leftInverse ρ μ f hf g hg hgf
    right_inv := map_leftInverse μ ρ g hg f hf hfg }

@[simp]
theorem mapEquiv_apply (x : completedGroup F) :
    mapEquiv ρ μ f hf g hg hgf hfg x = map ρ f hf x :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (x : completedGroup G) :
    (mapEquiv ρ μ f hf g hg hgf hfg).symm x = map μ g hg x :=
  (rfl)

end Equiv

section Congr

variable (e : ∀ k, F.obj (op k) ≃* G.obj (op k))
  (he : IsCompatible F G OrderHom.id fun k => (e k).toMonoidHom)

/-- A compatible family of isomorphisms of group towers identifies their compatible-family
completions. -/
def congr : completedGroup F ≃* completedGroup G :=
  mapEquiv OrderHom.id OrderHom.id (fun k => (e k).toMonoidHom) he
    (fun k => (e k).symm.toMonoidHom) he.symm
    (fun k => ⟨k, le_rfl, le_rfl, fun _ => (e k).symm_apply_apply _⟩)
    (fun k => ⟨k, le_rfl, le_rfl, fun _ => (e k).apply_symm_apply _⟩)

/-- The forward map is induced by the forward tower isomorphisms. -/
theorem congr_apply (x : completedGroup F) :
    congr e he x = map OrderHom.id (fun k => (e k).toMonoidHom) he x := (rfl)

/-- The inverse map is induced by the inverse tower isomorphisms. -/
theorem congr_symm_apply (x : completedGroup G) :
    (congr e he).symm x =
      map OrderHom.id (fun k => (e k).symm.toMonoidHom) he.symm x := (rfl)

/-- The tower isomorphism computes the induced equivalence at every projection. -/
@[simp]
theorem projection_congr (k : ℕ) (x : completedGroup F) :
    projection k (congr e he x) = e k (projection k x) :=
  projection_map OrderHom.id (fun k => (e k).toMonoidHom) he k x

/-- The inverse tower isomorphism computes the inverse completed equivalence. -/
@[simp]
theorem projection_congr_symm (k : ℕ) (x : completedGroup G) :
    projection k ((congr e he).symm x) = (e k).symm (projection k x) :=
  projection_map OrderHom.id (fun k => (e k).symm.toMonoidHom) he.symm k x

end Congr

end TauCeti.CompletedGroup
