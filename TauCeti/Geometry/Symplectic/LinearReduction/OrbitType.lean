/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.LinearReduction

import TauCeti.Geometry.Symplectic.Invariants

/-!
# Linear reduction along orbit-type subspaces

Let `(V, ω)` be a finite-dimensional real symplectic vector space with a semisimple representation
`π` of a group `H` by linear symplectic maps, and let `W` be an `H`-stable subspace. Write `V^H`
for the fixed vectors, which form a symplectic subspace
(`TauCeti.SymplecticForm.isSymplectic_invariants_of_isSemisimpleRepresentation`). This file studies
the two subspaces

`S = W^ω ∩ (W + V^H)`  and  `S_H = W^ω ∩ V^H`

and their reductions. They are the pointwise model of the orbit-type pieces of the level set of a
moment map. At a point `x` with compact stabilizer `H`, the tangent space `W = 𝔤 · x` of the orbit
is `H`-stable and `ker dμ_x = W^ω`. The points with stabilizer exactly `H` form a submanifold, open
in the fixed-point set of `H`, with tangent space `(T_x M)^H`, and the points with stabilizer
conjugate to `H` one with tangent space `𝔤 · x + (T_x M)^H`. In the local normal form of
Bates and Lerman, the corresponding pieces of the level `μ⁻¹(μ(x))` have the tangent spaces `S_H`
and `S` at `x`.

The kernel of `ω` on these subspaces does not depend on `V^H`:

* `S ∩ S^ω = W ∩ W^ω` (`TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_inf_orthogonal`);
* `S_H ∩ S_H^ω = W ∩ W^ω ∩ V^H`
  (`TauCeti.SymplecticForm.orthogonal_inf_invariants_inf_orthogonal`).

For the level of a moment map, `W ∩ W^ω` is the tangent space `𝔤_{μ(x)} · x` of the orbit of the
coadjoint stabilizer, so the null directions of the form on an orbit-type piece are the same as on
a regular level.

The proofs split everything along `V = V^H ⊕ (V^H)^ω`. A stable subspace splits along it as well,
`W = W^H + (W ∩ (V^H)^ω)`
(`TauCeti.SymplecticForm.inf_invariants_sup_inf_orthogonal_invariants_eq`), so the fixed vectors
`ω`-orthogonal to `W` are those `ω`-orthogonal to `W^H`
(`TauCeti.SymplecticForm.orthogonal_inf_invariants_eq`), and `S` is the sum of `W ∩ W^ω` and
`S_H` (`TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_eq`). Inside the symplectic space
`V^H` the subspace `S_H` is the symplectic complement of `W^H`, whose double complement is `W^H`
again.

The reduced spaces of `S` and `S_H` are both the fixed part of the symplectic slice
`W^ω ⧸ (W ∩ W^ω)`. The inclusion `S_H ≤ S` induces a linear symplectomorphism of reduced spaces
(`TauCeti.SymplecticForm.reducedSpaceInvariantsEquiv`), and the inclusion `S_H ≤ W^ω` induces an
injective map of reduced spaces preserving the reduced forms whose image is the subspace of the
slice fixed by `H` (`TauCeti.SymplecticForm.range_reducedSpaceMap_orthogonal_inf_invariants`).
Hence `dim (S ⧸ (S ∩ S^ω))` is the dimension of the fixed part of the slice
(`TauCeti.SymplecticForm.finrank_reducedSpace_orthogonal_inf_sup_invariants`).

## Main results

* `TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_inf_orthogonal`: `S ∩ S^ω = W ∩ W^ω`.
* `TauCeti.SymplecticForm.orthogonal_inf_invariants_inf_orthogonal`:
  `S_H ∩ S_H^ω = W ∩ W^ω ∩ V^H`.
* `TauCeti.SymplecticForm.reducedSpaceInvariantsEquiv`,
  `TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceInvariantsEquiv`: the reduced spaces of
  `S_H` and `S` are symplectomorphic through `[u] ↦ [u]`.
* `TauCeti.SymplecticForm.range_reducedSpaceMap_orthogonal_inf_invariants`: the reduced space of
  `S_H` is the fixed part of the symplectic slice.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12 (the splitting of the tangent space).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 2 (orbit-type pieces of the zero level).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 8.1 (the symplectic slice and orbit-type strata).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {H : Type*} [Group H] {π : Representation ℝ H V} [π.IsSemisimpleRepresentation]
  {W : Submodule ℝ V}

/-! ### The orbit-type subspaces -/

/-- **Fixed vectors orthogonal to a stable subspace.** For a semisimple representation `π`
preserving `ω` and an `H`-stable subspace `W`, a fixed vector is `ω`-orthogonal to `W` exactly when
it is `ω`-orthogonal to the fixed vectors of `W`: `W^ω ∩ V^H = (W^H)^ω ∩ V^H`. -/
theorem orthogonal_inf_invariants_eq (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants = ω.orthogonal (W ⊓ π.invariants) ⊓ π.invariants := by
  refine le_antisymm (inf_le_inf_right _ (ω.orthogonal_le inf_le_left))
    fun v ⟨hv, hvinv⟩ ↦ ⟨fun w hw ↦ ?_, hvinv⟩
  rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  have ha' : ω.toBilinForm a v = 0 := hv a ha
  have hb' : ω.toBilinForm b v = 0 := mem_orthogonal_iff'.1 hb.2 v hvinv
  rw [map_add, LinearMap.add_apply, ha', hb', add_zero]

/-- **The orbit-type subspace splits.** For a semisimple representation `π` preserving `ω` and an
`H`-stable subspace `W`, `W^ω ∩ (W + V^H) = (W ∩ W^ω) + (W^ω ∩ V^H)`. -/
theorem orthogonal_inf_sup_invariants_eq (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ (W ⊔ π.invariants) =
      W ⊓ ω.orthogonal W ⊔ ω.orthogonal W ⊓ π.invariants := by
  refine le_antisymm (fun v ⟨hv, hvs⟩ ↦ ?_)
    (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (inf_le_inf_left _ le_sup_right))
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hvs
  rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  -- The component `b ∈ W ∩ (V^H)^ω` is `ω`-orthogonal to `W`, since `v = a + b + u` is and `a + u`
  -- is a fixed vector.
  have hbW : b ∈ ω.orthogonal W := fun w' hw' ↦ by
    rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW] at hw'
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hw'
    have h1 : ω.toBilinForm a' b = 0 := hb.2 a' ha'.2
    have h2 : ω.toBilinForm b' (a + b + u) = 0 := hv b' hb'.1
    have h3 : ω.toBilinForm b' (a + u) = 0 :=
      mem_orthogonal_iff'.1 hb'.2 _ (add_mem ha.2 hu)
    have h4 : ω.toBilinForm b' b = 0 := by
      rw [add_right_comm, map_add, h3, zero_add] at h2
      exact h2
    rw [map_add, LinearMap.add_apply, h1, h4, add_zero]
  have hau : a + u ∈ ω.orthogonal W := by
    have := sub_mem hv hbW
    rwa [add_right_comm, add_sub_cancel_right] at this
  rw [show a + b + u = b + (a + u) by abel]
  exact Submodule.add_mem_sup ⟨hb.1, hbW⟩ ⟨hau, add_mem ha.2 hu⟩

variable [FiniteDimensional ℝ V]

/-- **The kernel of `ω` on the fixed orbit-type subspace.** For a semisimple representation `π`
preserving `ω` on a finite-dimensional space and an `H`-stable subspace `W`, the kernel of `ω` on
`S_H = W^ω ∩ V^H` is `W ∩ W^ω ∩ V^H`. -/
theorem orthogonal_inf_invariants_inf_orthogonal (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) =
      W ⊓ ω.orthogonal W ⊓ π.invariants := by
  refine le_antisymm (fun t ⟨⟨htW, htinv⟩, ht⟩ ↦ ?_)
    fun r ⟨⟨hrW, hrW'⟩, hrinv⟩ ↦ ⟨⟨hrW', hrinv⟩, fun y hy ↦ mem_orthogonal_iff'.1 hy.1 r hrW⟩
  -- A fixed vector `ω`-orthogonal to `S_H = (W^H)^ω ∩ V^H` is `ω`-orthogonal to `(W^H)^ω`, since
  -- `(V^H)^ω ≤ (W^H)^ω`, so it lies in `W^H`.
  refine ⟨⟨?_, htW⟩, htinv⟩
  have htop := (isSymplectic_iff_isCompl.1
    (isSymplectic_invariants_of_isSemisimpleRepresentation hπ)).sup_eq_top
  suffices t ∈ ω.orthogonal (ω.orthogonal (W ⊓ π.invariants)) by
    rw [ω.orthogonal_orthogonal] at this
    exact this.1
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : y ∈ _)
  have hb' : b ∈ ω.orthogonal (W ⊓ π.invariants) := ω.orthogonal_le inf_le_right hb
  have ha' : a ∈ ω.orthogonal W ⊓ π.invariants := by
    rw [orthogonal_inf_invariants_eq hπ hW]
    refine ⟨?_, ha⟩
    have := sub_mem hy hb'
    rwa [add_sub_cancel_right] at this
  have h1 : ω.toBilinForm a t = 0 := ht a ha'
  have h2 : ω.toBilinForm b t = 0 := mem_orthogonal_iff'.1 hb t htinv
  rw [map_add, LinearMap.add_apply, h1, h2, add_zero]

omit [π.IsSemisimpleRepresentation] [FiniteDimensional ℝ V] in
/-- The radical `W ∩ W^ω` of `W` is `ω`-orthogonal to the orbit-type subspace
`S = W^ω ∩ (W + V^H)`, since `S ≤ W^ω`. -/
private theorem inf_orthogonal_le_orthogonal_orthogonal_inf_sup :
    W ⊓ ω.orthogonal W ≤ ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) :=
  fun r hr _ hy ↦ mem_orthogonal_iff'.1 hy.1 r hr.1

/-- **The kernel of `ω` on the orbit-type subspace.** For a semisimple representation `π`
preserving `ω` on a finite-dimensional space and an `H`-stable subspace `W`, the kernel of `ω` on
`S = W^ω ∩ (W + V^H)` is the radical `W ∩ W^ω` of `W`, as for `W^ω` itself. -/
theorem orthogonal_inf_sup_invariants_inf_orthogonal (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ (W ⊔ π.invariants) ⊓ ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) =
      W ⊓ ω.orthogonal W := by
  refine le_antisymm (fun v ⟨hv, hv'⟩ ↦ ?_) fun r hr ↦
    ⟨⟨hr.2, Submodule.mem_sup_left hr.1⟩, inf_orthogonal_le_orthogonal_orthogonal_inf_sup hr⟩
  rw [orthogonal_inf_sup_invariants_eq hπ hW] at hv
  obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
  -- The component `t ∈ S_H` is `ω`-orthogonal to `S ≥ S_H`, so it lies in the kernel on `S_H`.
  have ht' : t ∈ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) := by
    have := sub_mem hv' (inf_orthogonal_le_orthogonal_orthogonal_inf_sup (π := π) hr)
    rw [add_sub_cancel_left] at this
    exact ω.orthogonal_le (inf_le_inf_left _ le_sup_right) this
  have ht'' := (orthogonal_inf_invariants_inf_orthogonal hπ hW).le ⟨ht, ht'⟩
  exact add_mem hr ht''.1

/-! ### The reduced spaces -/

/-- The radical of `S_H = W^ω ∩ V^H` is `ω`-orthogonal to `S = W^ω ∩ (W + V^H)`. -/
private theorem orthogonal_inf_invariants_inf_orthogonal_le
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) ≤
      ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) := by
  rw [orthogonal_inf_invariants_inf_orthogonal hπ hW]
  exact inf_le_left.trans inf_orthogonal_le_orthogonal_orthogonal_inf_sup

/-- The radical of `S_H = W^ω ∩ V^H` is `ω`-orthogonal to `W^ω`, as it lies in `W`. This is the
condition for `[u] ↦ [u]` to map the reduced space of `S_H` to the symplectic slice
`W^ω ⧸ (W ∩ W^ω)` (`TauCeti.SymplecticForm.reducedSpaceMap`). -/
theorem orthogonal_inf_invariants_inf_orthogonal_le_orthogonal_orthogonal
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) ≤
      ω.orthogonal (ω.orthogonal W) := by
  rw [orthogonal_inf_invariants_inf_orthogonal hπ hW, ω.orthogonal_orthogonal]
  exact inf_le_left.trans inf_le_left

variable (ω π W) in
/-- **The reduced spaces of the two orbit-type subspaces agree.** For a semisimple representation
`π` preserving `ω` on a finite-dimensional space and an `H`-stable subspace `W`, the inclusion of
`S_H = W^ω ∩ V^H` into `S = W^ω ∩ (W + V^H)` induces the linear isomorphism `[u] ↦ [u]` of their
reduced spaces, a symplectomorphism
(`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceInvariantsEquiv`). -/
noncomputable def reducedSpaceInvariantsEquiv (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.ReducedSpace (ω.orthogonal W ⊓ π.invariants) ≃ₗ[ℝ]
      ω.ReducedSpace (ω.orthogonal W ⊓ (W ⊔ π.invariants)) :=
  LinearEquiv.ofBijective
    (ω.reducedSpaceMap (inf_le_inf_left _ le_sup_right)
      (orthogonal_inf_invariants_inf_orthogonal_le hπ hW))
    ⟨injective_reducedSpaceMap _ _, surjective_reducedSpaceMap _ _ <|
      (orthogonal_inf_sup_invariants_eq hπ hW).le.trans
        (sup_le (le_sup_of_le_right inf_orthogonal_le_orthogonal_orthogonal_inf_sup) le_sup_left)⟩

@[simp]
theorem reducedSpaceInvariantsEquiv_mk (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) (u : ↥(ω.orthogonal W ⊓ π.invariants)) :
    reducedSpaceInvariantsEquiv ω π W hπ hW (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (Submodule.inclusion (inf_le_inf_left _ le_sup_right) u) :=
  reducedSpaceMap_mk _ _ u

/-- The identification `[u] ↦ [u]` of the reduced spaces of `W^ω ∩ V^H` and `W^ω ∩ (W + V^H)` is
a linear symplectomorphism. -/
theorem isSymplectomorphism_reducedSpaceInvariantsEquiv
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    IsSymplectomorphism (ω.reduction _) (ω.reduction _)
      (reducedSpaceInvariantsEquiv ω π W hπ hW) :=
  isSymplectomorphism_iff.2 fun a b ↦ reduction_reducedSpaceMap _ _ a b

/-- **The reduced space of `S_H` is the fixed part of the symplectic slice.** For a semisimple
representation `π` preserving `ω` on a finite-dimensional space, an `H`-stable subspace `W`, and
the representation `πV` induced on the symplectic slice `W^ω ⧸ (W ∩ W^ω)` by `[u] ↦ [π h u]`, the
map `[u] ↦ [u]` from the reduced space of `S_H = W^ω ∩ V^H` to the slice, which is injective and
preserves the reduced forms, has image the vectors of the slice fixed by `πV`. -/
theorem range_reducedSpaceMap_orthogonal_inf_invariants
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W)
    {πV : Representation ℝ H (ω.ReducedSpace (ω.orthogonal W))}
    (hπV : ∀ h (u u' : ω.orthogonal W), (u' : V) = π h u →
      πV h (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    LinearMap.range (ω.reducedSpaceMap inf_le_left
        (orthogonal_inf_invariants_inf_orthogonal_le_orthogonal_orthogonal hπ hW)) =
      πV.invariants := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨a, rfl⟩ h
    induction a using Submodule.Quotient.induction_on with | H u => ?_
    rw [reducedSpaceMap_mk]
    exact hπV h _ _ ((Representation.mem_invariants π _).1 u.property.2 h).symm
  · -- An equivariant lift of the slice sends fixed vectors of `πV` to fixed vectors of `π`.
    obtain ⟨s, hs, hsπ⟩ := exists_equivariant_lift_reducedSpace hπ
      (fun h _ hu ↦ apply_mem_orthogonal hπ hW h hu) hπV
    have hsv : (s v : V) ∈ ω.orthogonal W ⊓ π.invariants := ⟨(s v).property, fun h ↦ by
      rw [← hsπ, (Representation.mem_invariants πV v).1 hv h]⟩
    refine ⟨Submodule.Quotient.mk ⟨s v, hsv⟩, ?_⟩
    rw [reducedSpaceMap_mk]
    exact (congrArg Submodule.Quotient.mk (Subtype.ext rfl)).trans (hs v)

/-- **The dimension of the reduced orbit-type subspace.** For a semisimple representation `π`
preserving `ω` on a finite-dimensional space and an `H`-stable subspace `W`, the reduced space of
`S = W^ω ∩ (W + V^H)` has the dimension of the fixed part of the symplectic slice
`W^ω ⧸ (W ∩ W^ω)`, for the representation `πV` induced by `[u] ↦ [π h u]`. -/
theorem finrank_reducedSpace_orthogonal_inf_sup_invariants
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W)
    {πV : Representation ℝ H (ω.ReducedSpace (ω.orthogonal W))}
    (hπV : ∀ h (u u' : ω.orthogonal W), (u' : V) = π h u →
      πV h (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    Module.finrank ℝ (ω.ReducedSpace (ω.orthogonal W ⊓ (W ⊔ π.invariants))) =
      Module.finrank ℝ πV.invariants := by
  rw [← (reducedSpaceInvariantsEquiv ω π W hπ hW).finrank_eq,
    ← range_reducedSpaceMap_orthogonal_inf_invariants hπ hW hπV,
    LinearMap.finrank_range_of_inj (injective_reducedSpaceMap _ _)]

end TauCeti.SymplecticForm
