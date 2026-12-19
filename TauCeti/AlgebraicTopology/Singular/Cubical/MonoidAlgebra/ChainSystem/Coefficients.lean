/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.TwistingChainSystem

/-!
# Change of coefficients for twisting chain systems

A ring homomorphism `φ : R →+* R'` applies coefficientwise to normalized cubical chains
(`TauCeti.NormalizedCubicalChain.mapRingHom`). This file shows that it is compatible with the
operations out of which twisting chain systems are built, and so carries a twisting chain system
with coefficients in `R` to one with coefficients in `R'`.

* It is multiplicative for the cross product, `φ (a × b) = φ a × φ b`
  (`TauCeti.NormalizedCubicalChain.mapRingHom_crossProduct`, in
  `TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Coefficients`).
* On the direct sum `⨁ n, C^□_n(X; R)` it is the `φ`-semilinear map
  `TauCeti.cubicalChainSumMapRingHom`, which preserves the grading, commutes with the differential,
  with push-forwards along maps of spaces and with the pairings `f_* (a × b)`.
* Hence it carries twisting sums to twisting sums, and a twisting chain system `S` over `R` to the
  twisting chain system `S.mapRingHom φ` over `R'` with chains `φ (s x y)`
  (`TauCeti.TwistingChainSystem.mapRingHom`).
* On `0`-chains, the formal combinations of points, it applies `φ` to the coefficient of each point
  (`TauCeti.NormalizedCubicalChain.zeroEquiv_mapRingHom`, in
  `TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients`), so the `0`-chains of
  `S.mapRingHom φ` are those of `S` with coefficients changed along `φ`
  (`TauCeti.TwistingChainSystem.zeroEquiv_mapRingHom_chain`).

* A chain representing a relative class `μ` goes to a chain representing its image `φ_* μ` under
  change of coefficients in relative cubical homology
  (`TauCeti.IsRepresentingChain.mapRingHom`), so a twisting chain system representing classes
  `μ x y` goes to one representing the classes `φ_* (μ x y)`
  (`TauCeti.TwistingChainSystem.IsRepresenting.mapRingHom`).

With `φ` the map `ℤ →+* R` this turns the twisting chain systems with integral coefficients of
Morse theory, whose `0`-chains are the signed counts of the rigid trajectories, into chain systems
over every commutative ring with the same signed counts. Over `𝔽₂` it forgets the signs. Change of
coefficients carries an integral fundamental class relative to a subspace `B` of a `T₁` space to a
fundamental class, provided the complement of `B` lies in an open manifold
(`TauCeti.IsFundamentalClassRel.cubicalHomologyMapRingHom`). So an integral chain system
representing fundamental classes of such pairs, as the trajectory spaces relative to their
boundaries, becomes one over every commutative ring.

## Main definitions

* `TauCeti.cubicalChainSumMapRingHom X φ`: change of coefficients on `⨁ n, C^□_n(X; R)`.
* `TauCeti.TwistingChainSystem.mapRingHom`: the twisting chain system with coefficients changed
  along a ring homomorphism.

## Main results

* `TauCeti.cubicalChainDifferential_cubicalChainSumMapRingHom`,
  `TauCeti.cubicalChainSumMapRingHom_cubicalChainSumPairing`,
  `TauCeti.cubicalChainSumMapRingHom_twistingChainSum`: it commutes with the differential, the
  pairings and the twisting sums.
* `TauCeti.TwistingChainSystem.IsRepresenting.mapRingHom`: it carries representing chain systems
  to representing chain systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']

/-! ### The direct sum of the chains -/

section Sum

variable (X) in
/-- **Change of coefficients on the direct sum** `⨁ n, C^□_n(X; R)` of the normalized cubical
chains along a ring homomorphism `φ : R →+* R'`, applied to each dimension. -/
def cubicalChainSumMapRingHom (φ : R →+* R') :
    normalizedCubicalChainAlgebra X R →ₛₗ[φ] normalizedCubicalChainAlgebra X R' where
  toFun := DirectSum.map fun n ↦ (mapRingHom X φ n).toAddMonoidHom
  map_add' := map_add _
  map_smul' r a := DFinsupp.ext fun n ↦ by
    simp only [DirectSum.map_apply, DirectSum.smul_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.map_smulₛₗ]

/-- The dimension `n` component of a change of coefficients is the change of coefficients of the
component. -/
@[simp]
theorem cubicalChainSumMapRingHom_apply (φ : R →+* R') (a : normalizedCubicalChainAlgebra X R)
    (n : ℕ) : cubicalChainSumMapRingHom X φ a n = mapRingHom X φ n (a n) :=
  DirectSum.map_apply (fun n ↦ (mapRingHom X φ n).toAddMonoidHom) n a

/-- Change of coefficients on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainSumMapRingHom_lof (φ : R →+* R') {n : ℕ} (c : NormalizedCubicalChain X R n) :
    cubicalChainSumMapRingHom X φ (cubicalChainLof X R n c) =
      cubicalChainLof X R' n (mapRingHom X φ n c) := by
  rw [cubicalChainLof, DirectSum.lof_eq_of, cubicalChainLof, DirectSum.lof_eq_of]
  exact DirectSum.map_of _ n c

/-- Change of coefficients along the identity is the identity. -/
@[simp]
theorem cubicalChainSumMapRingHom_id (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumMapRingHom X (RingHom.id R) a = a :=
  DFinsupp.ext fun n ↦ by simp

/-- **Changes of coefficients compose**: changing along `φ` and then along `ψ` is changing along
`ψ ∘ φ`. -/
theorem cubicalChainSumMapRingHom_cubicalChainSumMapRingHom (φ : R →+* R') (ψ : R' →+* R'')
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumMapRingHom X ψ (cubicalChainSumMapRingHom X φ a) =
      cubicalChainSumMapRingHom X (ψ.comp φ) a :=
  haveI : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  DFinsupp.ext fun n ↦ by
    simp only [cubicalChainSumMapRingHom_apply, mapRingHom_comp (φ := φ) (ψ := ψ) (χ := ψ.comp φ),
      LinearMap.comp_apply]

/-- Change of coefficients preserves the grading. -/
theorem cubicalChainSumMapRingHom_mem (φ : R →+* R') {i : ℤ}
    {a : normalizedCubicalChainAlgebra X R} (ha : a ∈ cubicalChainGrading X R i) :
    cubicalChainSumMapRingHom X φ a ∈ cubicalChainGrading X R' i := by
  rcases (mem_cubicalChainGrading_iff X R).1 ha with rfl | ⟨n, c, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · exact (mem_cubicalChainGrading_iff X R').2
      (Or.inr ⟨n, _, hn, (cubicalChainSumMapRingHom_lof φ c).symm⟩)

/-- **Change of coefficients is a chain map**: it commutes with the boundary. -/
theorem cubicalChainDifferential_cubicalChainSumMapRingHom (φ : R →+* R')
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainDifferential X R' (cubicalChainSumMapRingHom X φ a) =
      cubicalChainSumMapRingHom X φ (cubicalChainDifferential X R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', map_add, map_add]
  | of n c =>
    rw [← DirectSum.lof_eq_of R, cubicalChainSumMapRingHom_lof]
    rcases n with _ | k
    · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero, map_zero]
    · rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
        cubicalChainSumMapRingHom_lof, mapRingHom_boundary]

/-- Change of coefficients commutes with the push-forward along a map of spaces. -/
theorem cubicalChainSumMapRingHom_cubicalChainSumMap (φ : R →+* R') (f : C(X, Y))
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumMapRingHom Y φ (cubicalChainSumMap R f a) =
      cubicalChainSumMap R' f (cubicalChainSumMapRingHom X φ a) :=
  DFinsupp.ext fun n ↦ by
    simp only [cubicalChainSumMapRingHom_apply, cubicalChainSumMap_apply, mapRingHom_map]

/-- **Change of coefficients commutes with the pairing** `a ⊗ b ↦ f_* (a × b)` of a map
`f : X × Y → Z`. -/
theorem cubicalChainSumMapRingHom_cubicalChainSumPairing (φ : R →+* R') (f : C(X × Y, Z))
    (a : normalizedCubicalChainAlgebra X R) (b : normalizedCubicalChainAlgebra Y R) :
    cubicalChainSumMapRingHom Z φ (cubicalChainSumPairing R f a b) =
      cubicalChainSumPairing R' f (cubicalChainSumMapRingHom X φ a)
        (cubicalChainSumMapRingHom Y φ b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | of p c =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | of q c' =>
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, cubicalChainSumPairing_lof_lof,
        cubicalChainSumMapRingHom_lof, cubicalChainSumMapRingHom_lof,
        cubicalChainSumMapRingHom_lof, cubicalChainSumPairing_lof_lof, mapRingHom_map,
        mapRingHom_crossProduct]

end Sum

/-! ### Twisting chain systems -/

section TwistingChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}

/-- **Change of coefficients of the twisting sum**: the twisting sum of chains with coefficients
changed along `φ` is the change of coefficients of the twisting sum. -/
theorem cubicalChainSumMapRingHom_twistingChainSum (φ : R →+* R')
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R) (x y : P) :
    cubicalChainSumMapRingHom (M x y) φ (twistingChainSum ind ι R s x y) =
      twistingChainSum ind ι R' (fun x y ↦ cubicalChainSumMapRingHom (M x y) φ (s x y)) x y := by
  rw [twistingChainSum_def, twistingChainSum_def, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, cubicalChainSumMapRingHom_cubicalChainSumPairing]

namespace TwistingChainSystem

/-- **Change of coefficients of a twisting chain system** along a ring homomorphism
`φ : R →+* R'`: the twisting chain system over `R'` whose chains are the chains of `S` with
coefficients changed along `φ`. The twisting equation is preserved because change of coefficients
commutes with the differential and with the pairings. -/
def mapRingHom (S : TwistingChainSystem ind ι R) (φ : R →+* R') : TwistingChainSystem ind ι R' where
  chain x y := cubicalChainSumMapRingHom (M x y) φ (S.chain x y)
  mem_graded x y := cubicalChainSumMapRingHom_mem φ (S.mem_graded x y)
  twisting x y := by
    rw [cubicalChainDifferential_cubicalChainSumMapRingHom, S.twisting,
      cubicalChainSumMapRingHom_twistingChainSum]

/-- The chains of the change of coefficients of a twisting chain system are the changes of
coefficients of its chains. -/
@[simp]
theorem mapRingHom_chain (S : TwistingChainSystem ind ι R) (φ : R →+* R') (x y : P) :
    (S.mapRingHom φ).chain x y = cubicalChainSumMapRingHom (M x y) φ (S.chain x y) :=
  (rfl)

/-- The `0`-chains of the change of coefficients of a twisting chain system, read as formal
combinations of points, have the coefficients of those of `S` changed along `φ`. -/
theorem zeroEquiv_mapRingHom_chain (S : TwistingChainSystem ind ι R) (φ : R →+* R') (x y : P)
    (w : M x y) :
    zeroEquiv (M x y) R' ((S.mapRingHom φ).chain x y 0) w =
      φ (zeroEquiv (M x y) R (S.chain x y 0) w) := by
  rw [mapRingHom_chain, cubicalChainSumMapRingHom_apply, zeroEquiv_mapRingHom,
    Finsupp.mapRange_apply]

/-- Change of coefficients along the identity is the identity. -/
@[simp]
theorem mapRingHom_id (S : TwistingChainSystem ind ι R) : S.mapRingHom (RingHom.id R) = S :=
  ext fun x y ↦ by rw [mapRingHom_chain, cubicalChainSumMapRingHom_id]

/-- **Changes of coefficients compose**: changing along `φ` and then along `ψ` is changing along
`ψ ∘ φ`. -/
@[simp]
theorem mapRingHom_mapRingHom (S : TwistingChainSystem ind ι R) (φ : R →+* R') (ψ : R' →+* R'') :
    (S.mapRingHom φ).mapRingHom ψ = S.mapRingHom (ψ.comp φ) :=
  ext fun x y ↦ by
    rw [mapRingHom_chain, mapRingHom_chain, mapRingHom_chain,
      cubicalChainSumMapRingHom_cubicalChainSumMapRingHom]

variable {N : P → P → Type*} [∀ x y, TopologicalSpace (N x y)]
  {κ : ∀ x y z, C(N x y × N y z, N x z)} {f : ∀ x y, C(M x y, N x y)}

/-- **Change of coefficients commutes with push-forwards** along maps of the spaces compatible with
the composition maps. -/
theorem map_mapRingHom (S : TwistingChainSystem ind ι R) (φ : R →+* R')
    (hf : ∀ x z y (u : M x z) (v : M z y), f x y (ι x z y (u, v)) = κ x z y (f x z u, f z y v)) :
    (S.mapRingHom φ).map f hf = (S.map f hf).mapRingHom φ :=
  ext fun x y ↦ by
    rw [map_chain, mapRingHom_chain, mapRingHom_chain, map_chain,
      cubicalChainSumMapRingHom_cubicalChainSumMap]

end TwistingChainSystem

end TwistingChainSystem

/-! ### Representing chain systems -/

section Representing

universe u

variable {k k' : Type u} [CommRing k] [CommRing k']

/-- **Change of coefficients of a representing chain.** If `a` represents the class `μ` of the
relative cubical homology `Hₙ(X, A; k)`, then `φ a` represents its image `φ_* μ` in
`Hₙ(X, A; k')`. -/
theorem IsRepresentingChain.mapRingHom {X : TopCat.{u}} {A : Set X} (φ : k →+* k') {n : ℕ}
    {a : normalizedCubicalChainAlgebra X k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n} (ha : IsRepresentingChain a μ) :
    IsRepresentingChain (cubicalChainSumMapRingHom X φ a)
      ((TopPair.ofSubset A).cubicalHomologyMapRingHom φ n μ) := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ _).1 ha
  exact (isRepresentingChain_iff _ _).2
    ⟨_, (cubicalChainSumMapRingHom_lof φ c).symm, hc.mapRingHom φ⟩

/-- **Change of coefficients of a representing chain system.** If the twisting chain system `S`
represents the classes `μ x y`, then `S.mapRingHom φ` represents their images `φ_* (μ x y)`. -/
theorem TwistingChainSystem.IsRepresenting.mapRingHom {P : Type*} [Fintype P] {ind : P → ℤ}
    {M : P → P → TopCat.{u}} {ι : ∀ x y z, C(M x y × M y z, M x z)} {A : ∀ x y, Set (M x y)}
    {S : TwistingChainSystem ind ι k}
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat} (hS : S.IsRepresenting A μ) (φ : k →+* k') :
    (S.mapRingHom φ).IsRepresenting A
      (fun x y ↦ (TopPair.ofSubset (A x y)).cubicalHomologyMapRingHom φ _ (μ x y)) :=
  (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hxy ↦
    ((TwistingChainSystem.isRepresenting_iff _ _).1 hS x y hxy).mapRingHom φ

end Representing

end TauCeti
