/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Similitudes of a family of bilinear forms with one common multiplier

For a family `ψ i` of bilinear forms on modules `V i` over a commutative semiring `K`, and a
monoid `S` acting on `K`, the group `LinearMap.BilinForm.piSimilitudeGroup ψ S` consists of the
pairs `(g, c)` of a family `g i` of linear automorphisms of the `V i` and one unit `c : Sˣ` with
`ψ i (g i x) (g i y) = c • ψ i x y` for every `i`: each `(g i, c)` is a similitude of `ψ i`
(`LinearMap.similitudeGroup`), and all of them share the multiplier `c`.

When the index type is nonempty this is the subgroup of the product of the similitude groups of
the `ψ i` on which the multipliers agree (`LinearMap.BilinForm.piSimilitudeGroupToPi_injective`,
`LinearMap.BilinForm.mem_range_piSimilitudeGroupToPi_iff`). Recording the common multiplier as
data, as `LinearMap.similitudeGroup` does, keeps the construction meaningful for the empty family:
there it is `Sˣ`.

Acting block-diagonally embeds this group into the similitude group of the orthogonal sum
`LinearMap.BilinForm.pi ψ` (`LinearMap.BilinForm.piSimilitudeHom`), and its image consists of the
similitudes of the orthogonal sum that are block diagonal. Followed by restriction of scalars
along a trace, this is the restriction-of-scalars embedding of a product of symplectic similitude
groups with a common multiplier into a symplectic similitude group; see
`TauCeti.LinearAlgebra.BilinearForm.Transfer`.

## Main declarations

* `LinearMap.BilinForm.piSimilitudeGroup`: the family similitudes with one common multiplier.
* `LinearMap.BilinForm.piSimilitudeGroupToPi`: its map to the product of the similitude groups,
  injective for a nonempty family, with image the families of similitudes with equal multipliers.
* `LinearMap.BilinForm.piSimilitudeHom`: the block-diagonal embedding into the similitude group of
  the orthogonal sum, with `LinearMap.BilinForm.mem_range_piSimilitudeHom_iff`: its image consists
  of the block-diagonal similitudes.
-/

public section

namespace LinearMap.BilinForm

variable {K : Type*} [CommSemiring K] {ι : Type*} {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
  [∀ i, Module K (V i)] (ψ : ∀ i, LinearMap.BilinForm K (V i)) (S : Type*) [Monoid S]
  [DistribMulAction S K]

/-- The similitudes of a family of bilinear forms with one common multiplier: the pairs `(g, c)` of
a family of linear automorphisms `g i` of the `V i` and a unit `c` of `S` such that every
`(g i, c)` is a similitude of `ψ i`, that is `ψ i (g i x) (g i y) = c • ψ i x y`. -/
def piSimilitudeGroup : Subgroup ((∀ i, V i ≃ₗ[K] V i) × Sˣ) :=
  ⨅ i, ((ψ i).similitudeGroup S).comap
    ((Pi.evalMonoidHom (fun i ↦ V i ≃ₗ[K] V i) i).prodMap (MonoidHom.id Sˣ))

variable {ψ S} in
/-- A pair `(g, c)` is a similitude of the family `ψ` exactly when every `(g i, c)` is a similitude
of `ψ i`. -/
@[simp]
theorem mem_piSimilitudeGroup_iff {p : (∀ i, V i ≃ₗ[K] V i) × Sˣ} :
    p ∈ piSimilitudeGroup ψ S ↔ ∀ i, (p.1 i, p.2) ∈ (ψ i).similitudeGroup S := by
  simp [piSimilitudeGroup, Subgroup.mem_iInf]

/-- A similitude of the family `ψ` scales every member by the common multiplier. -/
theorem piSimilitudeGroup_map_app (p : piSimilitudeGroup ψ S) (i : ι) (x y : V i) :
    ψ i ((p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1 i x) ((p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1 i y) =
      (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).2 • ψ i x y :=
  mem_similitudeGroup_iff.1 (mem_piSimilitudeGroup_iff.1 p.property i) x y

/-! ### The product of the similitude groups -/

/-- A similitude of the family `ψ`, viewed as a family of similitudes of the members `ψ i`. -/
def piSimilitudeGroupToPi : piSimilitudeGroup ψ S →* ∀ i, (ψ i).similitudeGroup S where
  toFun p i := ⟨((p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1 i, (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).2),
    mem_piSimilitudeGroup_iff.1 p.property i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_piSimilitudeGroupToPi_apply (p : piSimilitudeGroup ψ S) (i : ι) :
    (piSimilitudeGroupToPi ψ S p i : (V i ≃ₗ[K] V i) × Sˣ) =
      ((p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1 i, (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).2) := (rfl)

/-- For a nonempty family, a similitude of the family is determined by the similitudes of its
members. For the empty family it is not: the common multiplier is then arbitrary. -/
theorem piSimilitudeGroupToPi_injective [Nonempty ι] :
    Function.Injective (piSimilitudeGroupToPi ψ S) := by
  intro p q h
  have h' (i : ι) := congrArg (fun x : ∀ i, (ψ i).similitudeGroup S ↦
    ((x i : (V i ≃ₗ[K] V i) × Sˣ))) h
  simp only [coe_piSimilitudeGroupToPi_apply, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (funext fun i ↦ (h' i).1) (h' (Classical.arbitrary ι)).2)

/-- **Common multipliers.** A family of similitudes of the members `ψ i` comes from a similitude
of the family exactly when all of their multipliers agree. -/
theorem mem_range_piSimilitudeGroupToPi_iff {x : ∀ i, (ψ i).similitudeGroup S} :
    x ∈ (piSimilitudeGroupToPi ψ S).range ↔
      ∀ i j, (ψ i).similitudeMultiplier S (x i) = (ψ j).similitudeMultiplier S (x j) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩ i j
    simp
  obtain ⟨c, hc⟩ : ∃ c : Sˣ, ∀ i, (ψ i).similitudeMultiplier S (x i) = c := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, isEmptyElim⟩
    · exact ⟨_, fun i ↦ h i (Classical.arbitrary ι)⟩
  refine ⟨⟨(fun i ↦ (x i : (V i ≃ₗ[K] V i) × Sˣ).1, c), mem_piSimilitudeGroup_iff.2 fun i ↦ ?_⟩,
    funext fun i ↦ Subtype.ext (Prod.ext rfl ?_)⟩
  · simp [← hc i]
  · simpa using (hc i).symm

/-! ### The block-diagonal embedding -/

variable [Fintype ι]

/-- A similitude `(g, c)` of the family `ψ` acts block-diagonally on `∀ i, V i` as a similitude of
the orthogonal sum `pi ψ` with the same multiplier. -/
theorem piCongrRight_mem_similitudeGroup_pi (p : piSimilitudeGroup ψ S) :
    (LinearEquiv.piCongrRight (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1,
      (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).2) ∈ (pi ψ).similitudeGroup S := by
  refine mem_similitudeGroup_iff.2 fun x y ↦ ?_
  simp [piSimilitudeGroup_map_app, Finset.smul_sum]

/-- The block-diagonal embedding `(g, c) ↦ (∏ᵢ g i, c)` of the similitudes of the family `ψ` into
the similitude group of the orthogonal sum `pi ψ`. -/
def piSimilitudeHom : piSimilitudeGroup ψ S →* (pi ψ).similitudeGroup S where
  toFun p := ⟨_, piCongrRight_mem_similitudeGroup_pi ψ S p⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_piSimilitudeHom (p : piSimilitudeGroup ψ S) :
    (piSimilitudeHom ψ S p : ((∀ i, V i) ≃ₗ[K] (∀ i, V i)) × Sˣ) =
      (LinearEquiv.piCongrRight (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).1,
        (p : (∀ i, V i ≃ₗ[K] V i) × Sˣ).2) := (rfl)

/-- The block-diagonal embedding of the similitudes of a family into the similitude group of its
orthogonal sum is injective. -/
theorem piSimilitudeHom_injective : Function.Injective (piSimilitudeHom ψ S) := by
  classical
  intro p q h
  have h' := congrArg (fun e : (pi ψ).similitudeGroup S ↦
    (e : ((∀ i, V i) ≃ₗ[K] (∀ i, V i)) × Sˣ)) h
  simp only [coe_piSimilitudeHom, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext (funext fun i ↦ LinearEquiv.ext fun x ↦ ?_) h'.2)
  simpa using congrArg (· i) (LinearEquiv.congr_fun h'.1 (Pi.single i x))

/-- **Block-diagonal similitudes.** A similitude of the orthogonal sum `pi ψ` comes from a
similitude of the family `ψ` exactly when it acts block-diagonally, by a family of automorphisms
of the `V i`; the multiplier of that family is then the multiplier of the similitude. -/
theorem mem_range_piSimilitudeHom_iff {p : (pi ψ).similitudeGroup S} :
    p ∈ (piSimilitudeHom ψ S).range ↔
      ∃ g : ∀ i, V i ≃ₗ[K] V i,
        (p : ((∀ i, V i) ≃ₗ[K] (∀ i, V i)) × Sˣ).1 = LinearEquiv.piCongrRight g := by
  classical
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  refine ⟨⟨(g, (p : ((∀ i, V i) ≃ₗ[K] (∀ i, V i)) × Sˣ).2),
    mem_piSimilitudeGroup_iff.2 fun i ↦ mem_similitudeGroup_iff.2 fun x y ↦ ?_⟩,
    Subtype.ext (Prod.ext hg.symm rfl)⟩
  have e (z : V i) : LinearEquiv.piCongrRight g (Pi.single i z) = Pi.single i (g i z) :=
    funext (Pi.apply_single (fun j ↦ g j) (fun j ↦ map_zero (g j)) i z)
  simpa only [hg, e, pi_apply_single_left, Pi.single_eq_same] using
    (pi ψ).similitudeGroup_map_app S p (Pi.single i x) (Pi.single i y)

end LinearMap.BilinForm
