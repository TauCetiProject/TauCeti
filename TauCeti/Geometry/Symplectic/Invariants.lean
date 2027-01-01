/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Geometry.Symplectic.AlmostComplex.Invariants
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.PolarCompatible
public import TauCeti.RepresentationTheory.Coinvariants.Semisimple
public import TauCeti.RepresentationTheory.Continuous.Intertwining

import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.InvariantForm.Invariants
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Fixed vectors of symplectic representations

Let a compact group `G` act continuously and linearly on a finite-dimensional real vector space
`E`, preserving a symplectic form `ω`. The subspace `E^G` of vectors fixed by every element of `G`
is then a **symplectic subspace**: `ω` restricts to it nondegenerately
(`TauCeti.SymplecticForm.isSymplectic_invariants`). The same holds for the vectors fixed by any
subgroup of `G` (`TauCeti.SymplecticForm.isSymplectic_invariants_comp_subtype`). Hence
`E = E^G ⊕ (E^G)^ω`, and the symplectic complement `(E^G)^ω` carries the **normal representation**
(`TauCeti.SymplecticForm.normalSubrepresentation`): a symplectic representation of `G` without
nonzero fixed vectors (`TauCeti.SymplecticForm.IsSymplectic.invariants_normalSubrepresentation`).

This is the linear model of the fixed locus of a compact group of symplectomorphisms: applied to the
isotropy representation on a tangent space, it shows that the invariant tangent vectors at a fixed
point form a symplectic subspace, with the normal representation acting on its symplectic
complement.

Compactness cannot be dropped: the shear `(q, p) ↦ (q + p, p)` of `ℝ²` is symplectic, and the line
`p = 0` of its fixed vectors is isotropic. Compactness enters only through an invariant compatible
complex structure `J` (`TauCeti.SymplecticForm.exists_compatible_forall_isComplexLinearMap`). The
underlying statement holds for any representation by maps commuting with an almost complex
structure `J` tamed by `ω`: its invariants are `J`-stable, and a `J`-stable subspace `L` is
symplectic, because a vector `v ∈ L ∩ L^ω` has `ω (v, J v) = 0`
(`TauCeti.SymplecticForm.Tames.isSymplectic_of_mem_invtSubmodule`,
`TauCeti.SymplecticForm.Tames.isSymplectic_invariants`).

Compactness can also be replaced by semisimplicity of the representation. The coinvariant kernel,
spanned by the vectors `ρ g v - v`, is `ω`-orthogonal to `E^G`
(`TauCeti.SymplecticForm.coinvariantsKer_le_orthogonal_invariants`), and a semisimple
representation is spanned by its fixed vectors and its coinvariant kernel. So every stable subspace
`W` splits as `W = W^G + (W ∩ (E^G)^ω)`
(`TauCeti.SymplecticForm.inf_invariants_sup_inf_orthogonal_invariants_eq`), and `E^G` is symplectic
(`TauCeti.SymplecticForm.isSymplectic_invariants_of_isSemisimpleRepresentation`, the symplectic case
of `TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants`).

Compactness can instead be replaced by an invariant inner product. If an arbitrary group acts on a
finite-dimensional real inner product space by linear isometries preserving `ω`, the polar
normalization `TauCeti.SymplecticForm.polarComplexStructure` of `ω` is such a `J`, so the fixed
vectors again form a symplectic subspace
(`TauCeti.SymplecticForm.isSymplectic_invariants_of_inner`). The shear preserves no inner product.

It also suffices that the operators of the representation form a bounded set, with no topology on
the group: the invertible operators in the closure of this set, with inverse in the closure, form a
compact group with the same fixed vectors
(`TauCeti.SymplecticForm.isSymplectic_invariants_of_isBounded_range`). The powers of the shear are
unbounded.

## Main definitions

* `TauCeti.SymplecticForm.normalSubrepresentation ω hρ`: the symplectic complement of the
  invariants of a representation `ρ` preserving `ω`, as a subrepresentation of `ρ`.

## Main results

* `TauCeti.SymplecticForm.Tames.isSymplectic_invariants`: the invariants of a representation by
  maps complex linear for an almost complex structure `J` tamed by `ω` form a symplectic subspace.
* `TauCeti.SymplecticForm.isSymplectic_invariants_of_inner`: the fixed vectors of a
  representation by linear isometries preserving `ω` form a symplectic subspace.
* `TauCeti.SymplecticForm.inf_invariants_sup_inf_orthogonal_invariants_eq`: for a semisimple
  representation preserving `ω`, a stable subspace is the sum of its fixed vectors and of its
  vectors `ω`-orthogonal to all fixed vectors.
* `TauCeti.SymplecticForm.isSymplectic_invariants_of_isSemisimpleRepresentation`: the fixed vectors
  of a semisimple representation preserving `ω` form a symplectic subspace.
* `TauCeti.SymplecticForm.apply_mem_orthogonal`: the symplectic complement of a subspace stable
  under a group preserving `ω` is stable too.
* `TauCeti.SymplecticForm.apply_mem_orthogonal_range`: in particular so is the symplectic
  complement of the image of an equivariant linear map.
* `TauCeti.SymplecticForm.IsSymplectic.invariants_normalSubrepresentation`: when the invariants
  are symplectic, the normal representation has no nonzero fixed vector.
* `TauCeti.SymplecticForm.isSymplectic_invariants`: the fixed vectors of a continuous symplectic
  representation of a compact group form a symplectic subspace.
* `TauCeti.SymplecticForm.isSymplectic_invariants_comp_subtype`: so do the fixed vectors of each of
  its subgroups.
* `TauCeti.SymplecticForm.isSymplectic_invariants_ofDistribMulAction`: the same for a continuous
  linear action of a compact group given as a `DistribMulAction`.
* `TauCeti.SymplecticForm.isSymplectic_invariants_of_isBounded_range`: the fixed vectors of a
  symplectic representation of any group by a bounded set of operators form a symplectic subspace.
* `TauCeti.SymplecticForm.eq_zero_of_forall_mem_invariants_apply_eq_zero`: the same for a
  finite-dimensional stable subspace of a normed space with an alternating bilinear form.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}

/-! ### Subspaces stable under a tame almost complex structure -/

section Tames

variable {J : AlmostComplexStructure V}

/-- The vectors fixed by a representation of a group by maps complex linear for an almost complex
structure tamed by `ω` form a symplectic subspace. -/
theorem Tames.isSymplectic_invariants {G : Type*} [Group G] (hJ : ω.Tames J)
    {ρ : Representation ℝ G V} (hρ : ∀ g, IsComplexLinearMap J J (ρ g)) :
    ω.IsSymplectic ρ.invariants :=
  hJ.isSymplectic_of_mem_invtSubmodule (J.invariants_mem_invtSubmodule hρ)

end Tames

/-! ### Representations by linear isometries -/

section Isometric

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ω : SymplecticForm E} {ρ : Representation ℝ G E}

/-- **The fixed vectors of a group of symplectic isometries form a symplectic subspace.** On a
finite-dimensional real inner product space, the vectors fixed by a representation by linear
isometries preserving a symplectic form `ω` form a symplectic subspace. No compactness or
topology on the group is needed: the polar normalization of `ω` with respect to the invariant
inner product commutes with every group element
(`TauCeti.SymplecticForm.isComplexLinearMap_polarComplexStructure_of_inner`), so the fixed vectors
form a subspace stable under it
(`TauCeti.AlmostComplexStructure.invariants_mem_invtSubmodule`). -/
theorem isSymplectic_invariants_of_inner (hρ : ∀ g u v, inner ℝ (ρ g u) (ρ g v) = inner ℝ u v)
    (hω : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) : ω.IsSymplectic ρ.invariants :=
  Tames.isSymplectic_invariants ω.compatible_polarComplexStructure.tames fun g ↦
    ω.isComplexLinearMap_polarComplexStructure_of_inner (hρ g) (hω g)

end Isometric

/-! ### The normal representation -/

section Normal

variable {G : Type*} [Group G] {ρ : Representation ℝ G V}

/-- The symplectic complement of a subspace stable under a representation preserving `ω` is
stable under it as well. -/
theorem apply_mem_orthogonal (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) {L : Submodule ℝ V}
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (g : G) {v : V} (hv : v ∈ ω.orthogonal L) :
    ρ g v ∈ ω.orthogonal L := by
  rw [mem_orthogonal_iff] at hv ⊢
  intro y hy
  rw [← ρ.self_inv_apply g y, hρ]
  exact hv _ (hL g⁻¹ y hy)

/-- The symplectic complement of the image of an equivariant linear map into a representation
preserving `ω` is stable under the representation. -/
theorem apply_mem_orthogonal_range (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) {W : Type*}
    [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ G W} {ι : W →ₗ[ℝ] V}
    (hισ : ∀ g w, ι (σ g w) = ρ g (ι w)) (g : G) {v : V}
    (hv : v ∈ ω.orthogonal (LinearMap.range ι)) : ρ g v ∈ ω.orthogonal (LinearMap.range ι) :=
  apply_mem_orthogonal hρ (by rintro g _ ⟨w, rfl⟩; exact ⟨σ g w, hισ g w⟩) g hv

variable (ω) in
/-- The **normal representation** of a representation `ρ` preserving `ω`: the restriction of `ρ`
to the symplectic complement `(V^G)^ω` of its invariants. When `V` is finite-dimensional and the
invariants form a symplectic subspace, as they do for a continuous representation of a compact
group on a finite-dimensional space (`TauCeti.SymplecticForm.isSymplectic_invariants`),
`V = V^G ⊕ (V^G)^ω` and this is the symplectic representation of `G` on the normal space to its
fixed vectors. -/
noncomputable def normalSubrepresentation (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) :
    Subrepresentation ρ where
  toSubmodule := ω.orthogonal ρ.invariants
  apply_mem_toSubmodule :=
    apply_mem_orthogonal hρ fun g v hv ↦ by rwa [(Representation.mem_invariants ρ v).1 hv g]

@[simp]
theorem toSubmodule_normalSubrepresentation (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) :
    (ω.normalSubrepresentation hρ).toSubmodule = ω.orthogonal ρ.invariants :=
  (rfl)

@[simp]
theorem mem_normalSubrepresentation_iff (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) {v : V} :
    v ∈ ω.normalSubrepresentation hρ ↔ ∀ w ∈ ρ.invariants, ω w v = 0 :=
  mem_orthogonal_iff

/-- When the invariants of `ρ` form a symplectic subspace, the normal representation has no
nonzero fixed vector. -/
theorem IsSymplectic.invariants_normalSubrepresentation
    (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) (h : ω.IsSymplectic ρ.invariants) :
    (ω.normalSubrepresentation hρ).toRepresentation.invariants = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  refine Subtype.ext ((Submodule.disjoint_def.1 (isSymplectic_iff_disjoint.1 h)) v ?_ v.property)
  intro g
  simpa [Subrepresentation.toRepresentation_apply_coe] using
    congrArg Subtype.val ((Representation.mem_invariants _ v).1 hv g)

end Normal

/-! ### Semisimple representations -/

section Semisimple

variable {G : Type*} [Group G] {ρ : Representation ℝ G V}

/-- For a representation preserving `ω`, every vector `ρ g v - v` is `ω`-orthogonal to the fixed
vectors: the coinvariant kernel lies in the symplectic complement of the invariants. -/
theorem coinvariantsKer_le_orthogonal_invariants (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) :
    Representation.Coinvariants.ker ρ ≤ ω.orthogonal ρ.invariants :=
  fun _ hz ↦ mem_orthogonal_iff.2 fun _ hu ↦
    TauCeti.Representation.IsInvariantForm.apply_eq_zero_of_mem_coinvariantsKer
      (TauCeti.Representation.isInvariantForm_iff (B := ω.toBilinForm).2 hρ) hu hz

variable [ρ.IsSemisimpleRepresentation]

/-- **A stable subspace splits along the fixed vectors.** For a semisimple representation `ρ`
preserving `ω`, every stable subspace `W` is the sum of its fixed vectors and of its vectors
`ω`-orthogonal to all fixed vectors: `W = W^G + (W ∩ (V^G)^ω)`. -/
theorem inf_invariants_sup_inf_orthogonal_invariants_eq (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v)
    {W : Submodule ℝ V} (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    W ⊓ ρ.invariants ⊔ W ⊓ ω.orthogonal ρ.invariants = W := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun w hw ↦ ?_
  let SW : Subrepresentation ρ := ⟨W, fun g _ hw ↦ hW g _ hw⟩
  have : SW.toRepresentation.IsSemisimpleRepresentation :=
    SW.subtype.isSemisimpleRepresentation_of_injective SW.subtype_injective
  have hw' : (⟨w, hw⟩ : W) ∈ SW.toRepresentation.invariants ⊔
      Representation.Coinvariants.ker SW.toRepresentation := by
    rw [Representation.invariants_sup_coinvariantsKer_eq_top]
    exact Submodule.mem_top
  -- The coinvariant kernel of the restriction lies in that of `ρ`.
  have hker : ∀ b ∈ Representation.Coinvariants.ker SW.toRepresentation,
      (b : V) ∈ Representation.Coinvariants.ker ρ := fun b hb ↦
    Representation.coinvariantsKer_map_le SW.toRepresentation id W.subtype
      (fun g w ↦ SW.coe_toRepresentation_apply g w) (Submodule.mem_map_of_mem hb)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hw'
  refine Submodule.mem_sup.2 ⟨a, ⟨a.property, fun g ↦ ?_⟩, b,
    ⟨b.property, coinvariantsKer_le_orthogonal_invariants hρ (hker b hb)⟩,
    congrArg Subtype.val hab⟩
  exact (SW.coe_toRepresentation_apply g a).symm.trans
    (congrArg Subtype.val ((Representation.mem_invariants _ a).1 ha g))

/-- **The fixed vectors of a semisimple symplectic representation form a symplectic subspace.**
For a semisimple representation `ρ` of a group `G` preserving `ω`, the subspace `V^G` of fixed
vectors is symplectic. Continuous representations of compact groups on finite-dimensional spaces
are semisimple, the case of `TauCeti.SymplecticForm.isSymplectic_invariants`. -/
theorem isSymplectic_invariants_of_isSemisimpleRepresentation
    (hρ : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) : ω.IsSymplectic ρ.invariants :=
  isSymplectic_iff_nondegenerate_restrict.2 <|
    (ω.isRefl.domRestrict ρ.invariants).nondegenerate_iff_separatingLeft.2 <|
      TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants
        (TauCeti.Representation.isInvariantForm_iff (B := ω.toBilinForm).2 hρ) ω.nondegenerate.1

end Semisimple

/-! ### Compact groups -/

section Compact

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ω : SymplecticForm E} {π : ContRepresentation ℝ G E}

/-- The vectors fixed by each subgroup of a compact group acting continuously by linear
symplectic maps form a symplectic subspace. A single compatible complex structure commutes with
the whole group, so the subgroup need not be closed. -/
theorem isSymplectic_invariants_comp_subtype (hπ : Continuous π)
    (hω : ∀ g u v, ω (π g u) (π g v) = ω u v) (H : Subgroup G) :
    ω.IsSymplectic (Representation.invariants (π.toRepresentation.comp H.subtype)) := by
  obtain ⟨J, hJ, hπJ⟩ := ω.exists_compatible_forall_isComplexLinearMap π hπ hω
  exact Tames.isSymplectic_invariants hJ.tames fun g ↦ hπJ g

/-- **The fixed vectors of a compact group of symplectic maps form a symplectic subspace.** For a
continuous linear action of a compact group `G` on a finite-dimensional real vector space `E`
preserving a symplectic form `ω`, the subspace `E^G` of fixed vectors is symplectic. -/
theorem isSymplectic_invariants (hπ : Continuous π) (hω : ∀ g u v, ω (π g u) (π g v) = ω u v) :
    ω.IsSymplectic π.toRepresentation.invariants := by
  obtain ⟨J, hJ, hπJ⟩ := ω.exists_compatible_forall_isComplexLinearMap π hπ hω
  exact Tames.isSymplectic_invariants hJ.tames hπJ

/-- **The fixed vectors of a compact group of linear symplectic maps form a symplectic
subspace**, for a continuous linear action given as a `DistribMulAction`: the subspace of vectors
fixed by every element of a compact group `G` acting continuously and linearly on `E`, preserving
`ω`, is symplectic. -/
theorem isSymplectic_invariants_ofDistribMulAction [DistribMulAction G E] [SMulCommClass G ℝ E]
    [ContinuousSMul G E] (hω : ∀ (g : G) (u v : E), ω (g • u) (g • v) = ω u v) :
    ω.IsSymplectic (Representation.ofDistribMulAction ℝ G E).invariants := by
  have hπ : Continuous (Representation.ofDistribMulAction ℝ G E).toContRepresentation :=
    continuous_clm_apply.2 fun v ↦ by
      simp only [Representation.toContRepresentation_apply,
        Representation.ofDistribMulAction_apply_apply]
      fun_prop
  simpa using isSymplectic_invariants hπ fun g u v ↦ by simpa using hω g u v

end Compact

/-! ### Bounded representations -/

section Bounded

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ω : SymplecticForm E}

/-- **The fixed vectors of a bounded group of symplectic maps form a symplectic subspace.** If the
operators `ρ g` of a representation of a group `G` on a finite-dimensional real normed space form a
bounded set and preserve a symplectic form `ω`, then `ω` is nondegenerate on the subspace of fixed
vectors. The group needs no topology. -/
theorem isSymplectic_invariants_of_isBounded_range {ρ : ContRepresentation ℝ G E}
    (hρ : Bornology.IsBounded (Set.range ρ)) (hω : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v) :
    ω.IsSymplectic ρ.toRepresentation.invariants := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper_real _
  -- The invertible operators in the closure of the image, with inverse in the closure, form a
  -- compact group `K`.
  let S : Submonoid (E →L[ℝ] E) := (MonoidHom.mrange ρ.toMonoidHom).topologicalClosure
  have : CompactSpace S.units := isCompact_iff_compactSpace.1 <| S.units_isCompact <|
    (MonoidHom.coe_mrange ρ.toMonoidHom ▸ hρ).isCompact_closure
  let π : ContRepresentation ℝ S.units E :=
    .ofMonoidHom ((Units.coeHom (E →L[ℝ] E)).comp S.units.subtype)
  have hπ : Continuous π := Units.continuous_val.comp continuous_subtypeVal
  -- A closed condition satisfied by the operators `ρ g` is satisfied by the elements of `K`.
  have hS {C : Set (E →L[ℝ] E)} (hC : IsClosed C) (h : ∀ g, ρ g ∈ C) (k : S.units) : π k ∈ C :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact h g) hC k.property.1
  have hinv : ρ.toRepresentation.invariants = π.toRepresentation.invariants := by
    ext v
    simp only [Representation.mem_invariants, ContRepresentation.toRepresentation_apply]
    refine ⟨fun hv ↦ hS (C := {T | T v = v}) (isClosed_eq (by fun_prop) continuous_const) hv,
      fun hv g ↦ ?_⟩
    -- The unit of `S` given by `ρ g` acts through `π` as `ρ g`.
    exact hv ⟨ρ.toMonoidHom.toHomUnits g, subset_closure ⟨g, rfl⟩, subset_closure ⟨g⁻¹, rfl⟩⟩
  rw [hinv]
  refine isSymplectic_invariants hπ fun k u v ↦ hS (C := {T | ω (T u) (T v) = ω u v}) ?_
    (fun g ↦ hω g u v) k
  let Ω : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap ω.toBilinForm
  exact isClosed_eq (f := fun T : E →L[ℝ] E ↦ Ω (T u) (T v)) (by fun_prop) continuous_const

/-- **Nondegeneracy on the fixed vectors in a finite-dimensional subspace.** Let `Ω` be a bilinear
form on a normed space `X`, possibly infinite-dimensional, which is alternating and
nondegenerate on a finite-dimensional subspace `ℋ`. Let a group act linearly on `X`, and suppose
that it preserves `ℋ`, and that on `ℋ` it preserves `Ω` and acts by uniformly bounded operators.
Then `Ω` is nondegenerate on the fixed vectors in `ℋ`. -/
theorem eq_zero_of_forall_mem_invariants_apply_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : LinearMap.BilinForm ℝ X} {ℋ : Submodule ℝ X} [FiniteDimensional ℝ ℋ]
    (hΩ : ∀ v ∈ ℋ, Ω v v = 0) (hnd : ∀ v ∈ ℋ, (∀ w ∈ ℋ, Ω v w = 0) → v = 0)
    {ρ : Representation ℝ G X} (hℋ : ∀ g, ∀ v ∈ ℋ, ρ g v ∈ ℋ)
    (hρ : ∀ g, ∀ v ∈ ℋ, ∀ w ∈ ℋ, Ω (ρ g v) (ρ g w) = Ω v w) {C : ℝ}
    (hC : ∀ g, ∀ v ∈ ℋ, ‖ρ g v‖ ≤ C * ‖v‖) {v : X} (hv : v ∈ ℋ) (hvρ : v ∈ ρ.invariants)
    (h : ∀ w ∈ ℋ, w ∈ ρ.invariants → Ω v w = 0) : v = 0 := by
  let σ : SymplecticForm ℋ :=
    { toBilinForm := Ω.restrict ℋ
      isAlt a := hΩ a a.property
      nondegenerate := .ofSeparatingLeft fun a ha ↦
        Subtype.ext (hnd a a.property fun w hw ↦ ha ⟨w, hw⟩) }
  let π : Representation ℝ G ℋ := (⟨ℋ, hℋ⟩ : Subrepresentation ρ).toRepresentation
  have hb : Bornology.IsBounded (Set.range π.toContRepresentation) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun a ↦ ?_
    rw [Representation.toContRepresentation_apply]
    exact (hC g a a.property).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hπ (g : G) (a : ℋ) : (π g a : X) = ρ g a := Subrepresentation.coe_toRepresentation_apply ..
  have hσ : σ.IsSymplectic π.invariants := by
    rw [← π.toContRepresentation_toRepresentation]
    refine isSymplectic_invariants_of_isBounded_range hb fun g a b ↦ ?_
    rw [Representation.toContRepresentation_apply, Representation.toContRepresentation_apply]
    -- `σ` is the restriction of `Ω` to `ℋ`.
    change Ω (π g a : X) (π g b) = Ω a b
    rw [hπ, hπ]
    exact hρ g a a.property b b.property
  exact congrArg Subtype.val <| Submodule.disjoint_def.1 (isSymplectic_iff_disjoint.1 hσ) ⟨v, hv⟩
    ((π.mem_invariants _).2 fun g ↦ Subtype.ext ((hπ g _).trans ((ρ.mem_invariants v).1 hvρ g)))
    (mem_orthogonal_iff'.2 fun b hb ↦ h b b.property <| (ρ.mem_invariants _).2 fun g ↦
      (hπ g b).symm.trans (congrArg Subtype.val ((π.mem_invariants b).1 hb g)))

end Bounded

end TauCeti.SymplecticForm
