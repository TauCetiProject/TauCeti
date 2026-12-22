/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.CharacterMap
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Comparison

/-!
# Torus compatibility from simple-root compatibility

A homomorphism between the point groups of two Chevalley data that matches their positive
and negative simple root maps also matches their simple coroots: each coroot value is the
root word `n_i(s) n_i(1)⁻¹`. Taking products gives compatibility with restriction from the
full weight lattice over every commutative ring.

This determines the map on the actual torus whenever the source datum has full weight
lattice, or whenever the units of the value ring are divisible. In particular it supplies
the torus equation for root-preserving comparisons over algebraically closed fields. The
target torus map is restriction between the actual character lattices, in their chosen
bases, not an identification of their coordinate tuples.

No generation theorem for all points is needed, and no existence of a root-preserving
homomorphism is asserted. For a proper weight lattice over a general field the conclusion
only concerns the image of the full-weight parametrization: root compatibility alone need
not determine the map on the entire actual torus.

The coroot and full-weight statements are the case of identity node map, unit coefficients and
exponent one of `ChevalleyDatum.map_simpleCorootPoints_eq_simpleCorootPoints_pow` and
`ChevalleyDatum.map_torusPoints_fullWeightTorusRestriction_torusPointMap_of_rootSubgroupPoints`.

The same coroot and full-weight statements hold for a homomorphism defined only on the
elementary subgroup of the source (`ChevalleyDatum.map_mk_simpleCorootPoints` and
`ChevalleyDatum.map_mk_torusPoints_fullWeightTorusRestriction`). In particular such a map agrees
with restriction of characters at every elementary torus point whose parameter extends to the full
weight lattice (`ChevalleyDatum.map_mk_torusPoints_of_mem_range`); over a field every elementary
torus point has this form, as a consequence of the uniqueness in the Bruhat decomposition
(`TauCeti.DynkinType.ChevalleyDatum.torusPoints_mem_elementarySubgroup_iff`, in the module on
Steinberg's presentation of the elementary subgroup).

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemmas 19 and 28(c), and
  Corollary 5 to Theorem 4′.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D E : ChevalleyDatum t ht)
  {A : Type*} [CommRing A] (f : D.points A →* E.points A)

/-- Matching both signs of a simple root map forces compatibility with its simple coroot,
over every commutative ring. -/
theorem map_simpleCorootPoints_of_rootSubgroupPoints (i : Fin t.rank)
    (hpos : ∀ u, f (D.rootSubgroupPoints (t.simpleIndex ht i) A u) =
      E.rootSubgroupPoints (t.simpleIndex ht i) A u)
    (hneg : ∀ u, f (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u) =
        E.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) A u)
    (s : Aˣ) : f (D.simpleCorootPoints i A s) = E.simpleCorootPoints i A s := by
  simpa only [pow_one] using D.map_simpleCorootPoints_eq_simpleCorootPoints_pow E f 1 (pow_one _)
    (fun u => by simpa using hpos (Multiplicative.ofAdd u))
    (fun u => by simpa using hneg (Multiplicative.ofAdd u)) s

/-! ### Homomorphisms on the elementary subgroup -/

section Elementary

variable {D E} (f : D.elementarySubgroup A →* E.points A)

/-- A homomorphism on the elementary subgroup matching both signs of the `i`-th simple root
sends the simple coroot value `h_i(s) = n_i(s) n_i(1)⁻¹` to the corresponding simple coroot
value of the target. -/
theorem map_mk_simpleCorootPoints (i : Fin t.rank)
    (hpos : ∀ u, f ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ =
        E.rootSubgroupPoints (t.simpleIndex ht i) A u)
    (hneg : ∀ u, f ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
        D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ =
        E.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) A u)
    (s : Aˣ) :
    f ⟨D.simpleCorootPoints i A s, D.simpleCorootPoints_mem_elementarySubgroup A i s⟩ =
      E.simpleCorootPoints i A s := by
  -- Write the coroot value as a word in root elements inside the elementary subgroup.
  let x : Fin t.numRoots → A → D.elementarySubgroup A := fun γ u =>
    ⟨D.rootSubgroupPoints γ A (Multiplicative.ofAdd u),
      D.rootSubgroupPoints_mem_elementarySubgroup A γ _⟩
  have hword : (⟨D.simpleCorootPoints i A s, D.simpleCorootPoints_mem_elementarySubgroup A i s⟩ :
        D.elementarySubgroup A) =
      x (t.simpleIndex ht i) s *
          x ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            (t.simpleIndex ht i)) (-((s⁻¹ : Aˣ) : A)) * x (t.simpleIndex ht i) s *
        (x (t.simpleIndex ht i) ((1 : Aˣ) : A) *
          x ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            (t.simpleIndex ht i)) (-(((1 : Aˣ)⁻¹ : Aˣ) : A)) *
          x (t.simpleIndex ht i) ((1 : Aˣ) : A))⁻¹ := by
    apply Subtype.ext
    simp only [D.simpleCorootPoints_eq_weylElement_mul_inv, weylElement_def, x,
      Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hword, E.simpleCorootPoints_eq_weylElement_mul_inv, weylElement_def, weylElement_def]
  simp only [map_mul, map_inv, x, hpos, hneg]

variable
  (hpos : ∀ i u, f ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
    D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ =
      E.rootSubgroupPoints (t.simpleIndex ht i) A u)
  (hneg : ∀ i u, f ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
    (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
      D.rootSubgroupPoints_mem_elementarySubgroup A _ u⟩ =
      E.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) A u)

include hpos hneg

/-- A homomorphism on the elementary subgroup matching both signs of every simple root sends
every point of the image of the full-weight parametrization to the point of the target with the
same full-weight parameter. This is the agreement with restriction of characters on the
subgroup generated by the coroot values. -/
theorem map_mk_torusPoints_fullWeightTorusRestriction
    (u : Fin t.rank → Aˣ) :
    f ⟨D.torusPoints A (D.fullWeightTorusRestriction A u),
      D.torusPoints_mem_elementarySubgroup_of_mem_range A _ ⟨u, rfl⟩⟩ =
      E.torusPoints A (E.fullWeightTorusRestriction A u) := by
  have hprod : (⟨D.torusPoints A (D.fullWeightTorusRestriction A u),
      D.torusPoints_mem_elementarySubgroup_of_mem_range A _ ⟨u, rfl⟩⟩ :
        D.elementarySubgroup A) =
      (List.ofFn fun i => (⟨D.simpleCorootPoints i A (u i),
        D.simpleCorootPoints_mem_elementarySubgroup A i (u i)⟩ : D.elementarySubgroup A)).prod := by
    apply Subtype.ext
    simp only [Subgroup.val_list_prod, List.map_ofFn]
    rw [D.torusPoints_fullWeightTorusRestriction_eq_prod_simpleCorootPoints]
    rfl
  rw [hprod, map_list_prod, List.map_ofFn,
    E.torusPoints_fullWeightTorusRestriction_eq_prod_simpleCorootPoints]
  congr 2
  funext i
  exact map_mk_simpleCorootPoints f i (hpos i) (hneg i) (u i)

/-- A homomorphism on the elementary subgroup matching both signs of every simple root agrees
with restriction of characters at every actual torus point whose parameter extends to the full
weight lattice. Over a field every elementary torus point has this form, by the uniqueness in the
Bruhat decomposition. -/
theorem map_mk_torusPoints_of_mem_range (h : E.weightLattice ≤ D.weightLattice)
    (s : Fin t.rank → Aˣ) (hs : s ∈ (D.fullWeightTorusRestriction A).range) :
    f ⟨D.torusPoints A s, D.torusPoints_mem_elementarySubgroup_of_mem_range A s hs⟩ =
      E.torusPoints A (D.torusRestriction E h s) := by
  obtain ⟨u, rfl⟩ := hs
  rw [torusRestriction_fullWeightTorusRestriction]
  exact map_mk_torusPoints_fullWeightTorusRestriction f hpos hneg u

end Elementary

/-! ### Homomorphisms on all points -/

variable
  (hpos : ∀ i u, f (D.rootSubgroupPoints (t.simpleIndex ht i) A u) =
    E.rootSubgroupPoints (t.simpleIndex ht i) A u)
  (hneg : ∀ i u, f (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
    (t.simpleIndex ht i) (t.simpleIndex ht i)) A u) =
    E.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) A u)

include hpos hneg

/-- Root compatibility determines the map on the full-weight torus image, without assuming
that this image is the entire actual torus. -/
theorem map_torusPoints_fullWeightTorusRestriction_of_rootSubgroupPoints
    (s : Fin t.rank → Aˣ) :
    f (D.torusPoints A (D.fullWeightTorusRestriction A s)) =
      E.torusPoints A (E.fullWeightTorusRestriction A s) := by
  simpa using map_torusPoints_fullWeightTorusRestriction_torusPointMap_of_rootSubgroupPoints f id 1
    (fun _ => 1) (fun _ => pow_one _) (fun i u => by simpa using hpos i (Multiplicative.ofAdd u))
    (fun i u => by simpa using hneg i (Multiplicative.ofAdd u)) 1 (fun χ i => by simp) s

/-- If full-weight restriction reaches every source torus parameter, root compatibility
forces the actual torus equation by restriction of characters. -/
theorem map_torusPoints_of_rootSubgroupPoints_of_surjective
    (hs : Function.Surjective (D.fullWeightTorusRestriction A))
    (h : E.weightLattice ≤ D.weightLattice) (s : Fin t.rank → Aˣ) :
    f (D.torusPoints A s) = E.torusPoints A (D.torusRestriction E h s) := by
  obtain ⟨u, rfl⟩ := hs s
  rw [D.map_torusPoints_fullWeightTorusRestriction_of_rootSubgroupPoints E f hpos hneg,
    torusRestriction_fullWeightTorusRestriction]

/-- With divisible units, a root-preserving homomorphism matches the actual tori by restriction
of characters. In particular this applies over every algebraically closed field. -/
theorem map_torusPoints_of_rootSubgroupPoints [IsRootableBy Aˣ ℕ]
    (h : E.weightLattice ≤ D.weightLattice) (s : Fin t.rank → Aˣ) :
    f (D.torusPoints A s) = E.torusPoints A (D.torusRestriction E h s) :=
  D.map_torusPoints_of_rootSubgroupPoints_of_surjective E f hpos hneg
    (D.fullWeightTorusRestriction_surjective A) h s

/-- For a source datum with full weight lattice, matching the simple root maps forces the
actual torus equation over every commutative ring, not only over algebraically closed fields. -/
theorem map_torusPoints_of_rootSubgroupPoints_of_weightLattice_eq_top
    (hD : D.weightLattice = ⊤) (s : Fin t.rank → Aˣ) :
    f (D.torusPoints A s) =
      E.torusPoints A (D.torusRestriction E (le_top.trans hD.ge) s) :=
  D.map_torusPoints_of_rootSubgroupPoints_of_surjective E f hpos hneg
    (D.fullWeightTorusRestriction_surjective_of_weightLattice_eq_top A hD)
    (le_top.trans hD.ge) s

end TauCeti.DynkinType.ChevalleyDatum
