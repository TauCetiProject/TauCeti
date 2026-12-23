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
# Change of coefficients for chain systems

A ring homomorphism `φ : R →+* R'` applies coefficientwise to normalized cubical chains
(`TauCeti.NormalizedCubicalChain.mapRingHom`). This file shows that it is compatible with the
operations out of which twisting, continuation, parametrized and cell chain systems are built, and
so carries each of these chain systems with coefficients in `R` to one with coefficients in `R'`.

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
* In the same way it carries the continuation sums, parametrized sums and cell sums to those of the
  changed chains, so a continuation chain system `T` from `S` to `S'` becomes the continuation
  chain system `T.mapRingHom φ` from `S.mapRingHom φ` to `S'.mapRingHom φ`
  (`TauCeti.ContinuationChainSystem.mapRingHom`), a parametrized chain system `η` between `T₀` and
  `T₁` becomes one between `T₀.mapRingHom φ` and `T₁.mapRingHom φ`
  (`TauCeti.ParametrizedChainSystem.mapRingHom`), and a cell chain system over `S` becomes one over
  `S.mapRingHom φ` (`TauCeti.CellChainSystem.mapRingHom`). Their chains are the chains of the
  given systems with coefficients changed along `φ`, so their `0`-chains, the counts of the rigid
  continuation trajectories and of the rigid trajectories of a family, have their coefficients
  changed along `φ`, and their augmentations, such as those of the diagonal continuation chains
  and of the cells of index zero, are the images under `φ` of the original augmentations
  (`TauCeti.NormalizedCubicalChain.augment_mapRingHom`, in
  `TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients`). So a unit augmentation stays a
  unit.

* A chain representing a relative class `μ` goes to a chain representing its image `φ_* μ` under
  change of coefficients in relative cubical homology
  (`TauCeti.IsRepresentingChain.mapRingHom`), so a twisting chain system representing classes
  `μ x y` goes to one representing the classes `φ_* (μ x y)`
  (`TauCeti.TwistingChainSystem.IsRepresenting.mapRingHom`), and likewise for continuation,
  parametrized and cell chain systems
  (`TauCeti.ContinuationChainSystem.IsRepresenting.mapRingHom`,
  `TauCeti.ParametrizedChainSystem.IsRepresenting.mapRingHom`,
  `TauCeti.CellChainSystem.IsRepresenting.mapRingHom`).

With `φ` the map `ℤ →+* R` this turns the twisting chain systems with integral coefficients of
Morse theory, whose `0`-chains are the signed counts of the rigid trajectories, into chain systems
over every commutative ring with the same signed counts, and likewise the integral continuation
and parametrized chain systems, whose `0`-chains are the signed counts giving the coefficients of
the continuation maps and of the chain homotopies between them. Over `𝔽₂` it forgets the signs.
Change of coefficients carries an integral fundamental class relative to a subspace `B` of a `T₁`
space to a fundamental class, provided the complement of `B` lies in an open manifold
(`TauCeti.IsFundamentalClassRel.cubicalHomologyMapRingHom`). So an integral chain system
representing fundamental classes of such pairs, as the trajectory spaces and the continuation
spaces relative to their boundaries, becomes one over every commutative ring.

## Main definitions

* `TauCeti.cubicalChainSumMapRingHom X φ`: change of coefficients on `⨁ n, C^□_n(X; R)`.
* `TauCeti.TwistingChainSystem.mapRingHom`, `TauCeti.ContinuationChainSystem.mapRingHom`,
  `TauCeti.ParametrizedChainSystem.mapRingHom`, `TauCeti.CellChainSystem.mapRingHom`: the chain
  systems with coefficients changed along a ring homomorphism.

## Main results

* `TauCeti.cubicalChainDifferential_cubicalChainSumMapRingHom`,
  `TauCeti.cubicalChainSumMapRingHom_cubicalChainSumPairing`,
  `TauCeti.cubicalChainSumMapRingHom_twistingChainSum`: it commutes with the differential, the
  pairings and the twisting sums.
* `TauCeti.cubicalChainSumMapRingHom_continuationChainSum`,
  `TauCeti.cubicalChainSumMapRingHom_parametrizedChainSum`,
  `TauCeti.cubicalChainSumMapRingHom_cellChainSum`: it commutes with the continuation, parametrized
  and cell sums.
* `TauCeti.TwistingChainSystem.IsRepresenting.mapRingHom`,
  `TauCeti.ContinuationChainSystem.IsRepresenting.mapRingHom`,
  `TauCeti.ParametrizedChainSystem.IsRepresenting.mapRingHom`,
  `TauCeti.CellChainSystem.IsRepresenting.mapRingHom`: it carries representing chain systems to
  representing chain systems.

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

/-! ### Continuation chain systems -/

section ContinuationChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}

/-- **Change of coefficients of the continuation sum**: the continuation sum of chains with
coefficients changed along `φ` is the change of coefficients of the continuation sum. -/
theorem cubicalChainSumMapRingHom_continuationChainSum (φ : R →+* R')
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (s' : ∀ x y, normalizedCubicalChainAlgebra (M' x y) R)
    (ν : ∀ x y, normalizedCubicalChainAlgebra (N x y) R) (x : P) (y : Q) :
    cubicalChainSumMapRingHom (N x y) φ (continuationChainSum ind indQ κ κ' R s s' ν x y) =
      continuationChainSum ind indQ κ κ' R' (fun x y ↦ cubicalChainSumMapRingHom (M x y) φ (s x y))
        (fun x y ↦ cubicalChainSumMapRingHom (M' x y) φ (s' x y))
        (fun x y ↦ cubicalChainSumMapRingHom (N x y) φ (ν x y)) x y := by
  simp only [continuationChainSum_def, map_add, map_sum, Units.smul_def, map_zsmul,
    cubicalChainSumMapRingHom_cubicalChainSumPairing]

namespace ContinuationChainSystem

variable {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}

/-- **Change of coefficients of a continuation chain system** along a ring homomorphism
`φ : R →+* R'`: the continuation chain system over `R'`, from `S.mapRingHom φ` to
`S'.mapRingHom φ`, whose chains are the chains of `T` with coefficients changed along `φ`. The
continuation equation is preserved because change of coefficients commutes with the differential
and with the pairings. -/
def mapRingHom (T : ContinuationChainSystem κ κ' S S') (φ : R →+* R') :
    ContinuationChainSystem κ κ' (S.mapRingHom φ) (S'.mapRingHom φ) where
  chain x y := cubicalChainSumMapRingHom (N x y) φ (T.chain x y)
  mem_graded x y := cubicalChainSumMapRingHom_mem φ (T.mem_graded x y)
  continuation x y := by
    rw [cubicalChainDifferential_cubicalChainSumMapRingHom, T.continuation,
      cubicalChainSumMapRingHom_continuationChainSum, funext₂ (S.mapRingHom_chain φ),
      funext₂ (S'.mapRingHom_chain φ)]

/-- The chains of the change of coefficients of a continuation chain system are the changes of
coefficients of its chains. -/
@[simp]
theorem mapRingHom_chain (T : ContinuationChainSystem κ κ' S S') (φ : R →+* R') (x : P) (y : Q) :
    (T.mapRingHom φ).chain x y = cubicalChainSumMapRingHom (N x y) φ (T.chain x y) :=
  (rfl)

end ContinuationChainSystem

end ContinuationChainSystem

/-! ### Parametrized chain systems -/

section ParametrizedChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {N₀ N₁ H : P → Q → Type*}
  [∀ x y, TopologicalSpace (N₀ x y)] [∀ x y, TopologicalSpace (N₁ x y)]
  [∀ x y, TopologicalSpace (H x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
  {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)} {κ₀ : ∀ x y z, C(M x y × N₀ y z, N₀ x z)}
  {κ₀' : ∀ x y z, C(N₀ x y × M' y z, N₀ x z)} {κ₁ : ∀ x y z, C(M x y × N₁ y z, N₁ x z)}
  {κ₁' : ∀ x y z, C(N₁ x y × M' y z, N₁ x z)} {κH : ∀ x y z, C(M x y × H y z, H x z)}
  {κH' : ∀ x y z, C(H x y × M' y z, H x z)} {j₀ : ∀ x y, C(N₀ x y, H x y)}
  {j₁ : ∀ x y, C(N₁ x y, H x y)}

/-- **Change of coefficients of the parametrized sum**: the parametrized sum of chains with
coefficients changed along `φ` is the change of coefficients of the parametrized sum. -/
theorem cubicalChainSumMapRingHom_parametrizedChainSum (φ : R →+* R')
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (s' : ∀ x y, normalizedCubicalChainAlgebra (M' x y) R)
    (ν₀ : ∀ x y, normalizedCubicalChainAlgebra (N₀ x y) R)
    (ν₁ : ∀ x y, normalizedCubicalChainAlgebra (N₁ x y) R)
    (h : ∀ x y, normalizedCubicalChainAlgebra (H x y) R) (x : P) (y : Q) :
    cubicalChainSumMapRingHom (H x y) φ
        (parametrizedChainSum ind indQ κH κH' j₀ j₁ R s s' ν₀ ν₁ h x y) =
      parametrizedChainSum ind indQ κH κH' j₀ j₁ R'
        (fun x y ↦ cubicalChainSumMapRingHom (M x y) φ (s x y))
        (fun x y ↦ cubicalChainSumMapRingHom (M' x y) φ (s' x y))
        (fun x y ↦ cubicalChainSumMapRingHom (N₀ x y) φ (ν₀ x y))
        (fun x y ↦ cubicalChainSumMapRingHom (N₁ x y) φ (ν₁ x y))
        (fun x y ↦ cubicalChainSumMapRingHom (H x y) φ (h x y)) x y := by
  simp only [parametrizedChainSum_def, map_add, map_sub, map_sum, Units.smul_def, map_zsmul,
    cubicalChainSumMapRingHom_cubicalChainSumMap, cubicalChainSumMapRingHom_cubicalChainSumPairing]

namespace ParametrizedChainSystem

variable {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}
  {T₀ : ContinuationChainSystem κ₀ κ₀' S S'} {T₁ : ContinuationChainSystem κ₁ κ₁' S S'}

/-- **Change of coefficients of a parametrized chain system** along a ring homomorphism
`φ : R →+* R'`: the parametrized chain system over `R'`, between `T₀.mapRingHom φ` and
`T₁.mapRingHom φ`, whose chains are the chains of `η` with coefficients changed along `φ`. The
parametrized equation is preserved because change of coefficients commutes with the differential,
with the push-forwards and with the pairings. -/
def mapRingHom (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁) (φ : R →+* R') :
    ParametrizedChainSystem κH κH' j₀ j₁ (T₀.mapRingHom φ) (T₁.mapRingHom φ) where
  chain x y := cubicalChainSumMapRingHom (H x y) φ (η.chain x y)
  mem_graded x y := cubicalChainSumMapRingHom_mem φ (η.mem_graded x y)
  parametrized x y := by
    rw [cubicalChainDifferential_cubicalChainSumMapRingHom, η.parametrized,
      cubicalChainSumMapRingHom_parametrizedChainSum, funext₂ (S.mapRingHom_chain φ),
      funext₂ (S'.mapRingHom_chain φ), funext₂ (T₀.mapRingHom_chain φ),
      funext₂ (T₁.mapRingHom_chain φ)]

/-- The chains of the change of coefficients of a parametrized chain system are the changes of
coefficients of its chains. -/
@[simp]
theorem mapRingHom_chain (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁) (φ : R →+* R') (x : P)
    (y : Q) : (η.mapRingHom φ).chain x y = cubicalChainSumMapRingHom (H x y) φ (η.chain x y) :=
  (rfl)

end ParametrizedChainSystem

end ParametrizedChainSystem

/-! ### Cell chain systems -/

section CellChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {U : P → Type*}
  [∀ x, TopologicalSpace (U x)] {κ : ∀ x y, C(M x y × U y, U x)}

/-- **Change of coefficients of the cell sum**: the cell sum of chains with coefficients changed
along `φ` is the change of coefficients of the cell sum. -/
theorem cubicalChainSumMapRingHom_cellChainSum (φ : R →+* R')
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (σ : ∀ x, normalizedCubicalChainAlgebra (U x) R) (x : P) :
    cubicalChainSumMapRingHom (U x) φ (cellChainSum κ R s σ x) =
      cellChainSum κ R' (fun x y ↦ cubicalChainSumMapRingHom (M x y) φ (s x y))
        (fun x ↦ cubicalChainSumMapRingHom (U x) φ (σ x)) x := by
  simp only [cellChainSum_def, map_sum, cubicalChainSumMapRingHom_cubicalChainSumPairing]

namespace CellChainSystem

variable {S : TwistingChainSystem ind ι R}

/-- **Change of coefficients of a cell chain system** along a ring homomorphism `φ : R →+* R'`:
the cell chain system over `S.mapRingHom φ` whose chains are the chains of `C` with coefficients
changed along `φ`. -/
def mapRingHom (C : CellChainSystem κ S) (φ : R →+* R') : CellChainSystem κ (S.mapRingHom φ) where
  chain x := cubicalChainSumMapRingHom (U x) φ (C.chain x)
  mem_graded x := cubicalChainSumMapRingHom_mem φ (C.mem_graded x)
  differential_chain x := by
    rw [cubicalChainDifferential_cubicalChainSumMapRingHom, C.differential_chain,
      cubicalChainSumMapRingHom_cellChainSum, funext₂ (S.mapRingHom_chain φ)]

/-- The chains of the change of coefficients of a cell chain system are the changes of
coefficients of its chains. -/
@[simp]
theorem mapRingHom_chain (C : CellChainSystem κ S) (φ : R →+* R') (x : P) :
    (C.mapRingHom φ).chain x = cubicalChainSumMapRingHom (U x) φ (C.chain x) :=
  (rfl)

end CellChainSystem

end CellChainSystem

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

/-- **Change of coefficients of a representing continuation chain system.** If the continuation
chain system `T` represents the classes `μ x y`, then `T.mapRingHom φ` represents their images
`φ_* (μ x y)`. -/
theorem ContinuationChainSystem.IsRepresenting.mapRingHom {P : Type*} [Fintype P] {ind : P → ℤ}
    {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ}
    {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)] {N : P → Q → TopCat.{u}}
    {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
    {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
    {S : TwistingChainSystem ind ι k} {S' : TwistingChainSystem indQ ι' k}
    {A : ∀ x y, Set (N x y)} {T : ContinuationChainSystem κ κ' S S'}
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - indQ y).toNat} (hT : T.IsRepresenting A μ) (φ : k →+* k') :
    (T.mapRingHom φ).IsRepresenting A
      (fun x y ↦ (TopPair.ofSubset (A x y)).cubicalHomologyMapRingHom φ _ (μ x y)) :=
  (ContinuationChainSystem.isRepresenting_iff _ _).2 fun x y hxy ↦
    ((ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y hxy).mapRingHom φ

/-- **Change of coefficients of a representing parametrized chain system.** If the parametrized
chain system `η` represents the classes `μ x y`, then `η.mapRingHom φ` represents their images
`φ_* (μ x y)`. -/
theorem ParametrizedChainSystem.IsRepresenting.mapRingHom {P : Type*} [Fintype P] {ind : P → ℤ}
    {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ}
    {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)] {N₀ N₁ : P → Q → Type*}
    [∀ x y, TopologicalSpace (N₀ x y)] [∀ x y, TopologicalSpace (N₁ x y)]
    {H : P → Q → TopCat.{u}} {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)} {κ₀ : ∀ x y z, C(M x y × N₀ y z, N₀ x z)}
    {κ₀' : ∀ x y z, C(N₀ x y × M' y z, N₀ x z)} {κ₁ : ∀ x y z, C(M x y × N₁ y z, N₁ x z)}
    {κ₁' : ∀ x y z, C(N₁ x y × M' y z, N₁ x z)} {κH : ∀ x y z, C(M x y × H y z, H x z)}
    {κH' : ∀ x y z, C(H x y × M' y z, H x z)} {j₀ : ∀ x y, C(N₀ x y, H x y)}
    {j₁ : ∀ x y, C(N₁ x y, H x y)} {S : TwistingChainSystem ind ι k}
    {S' : TwistingChainSystem indQ ι' k} {T₀ : ContinuationChainSystem κ₀ κ₀' S S'}
    {T₁ : ContinuationChainSystem κ₁ κ₁' S S'} {A : ∀ x y, Set (H x y)}
    {η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁}
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - indQ y + 1).toNat} (hη : η.IsRepresenting A μ) (φ : k →+* k') :
    (η.mapRingHom φ).IsRepresenting A
      (fun x y ↦ (TopPair.ofSubset (A x y)).cubicalHomologyMapRingHom φ _ (μ x y)) :=
  (ParametrizedChainSystem.isRepresenting_iff _ _).2 fun x y hxy ↦
    ((ParametrizedChainSystem.isRepresenting_iff _ _).1 hη x y hxy).mapRingHom φ

/-- **Change of coefficients of a representing cell chain system.** If the cell chain system `C`
represents the classes `ν x`, then `C.mapRingHom φ` represents their images `φ_* (ν x)`. -/
theorem CellChainSystem.IsRepresenting.mapRingHom {P : Type*} [Fintype P] {ind : P → ℤ}
    {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {U : P → TopCat.{u}} {κ : ∀ x y, C(M x y × U y, U x)} {S : TwistingChainSystem ind ι k}
    {B : ∀ x, Set (U x)} {C : CellChainSystem κ S}
    {ν : ∀ x, ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology (ind x).toNat}
    (hC : C.IsRepresenting B ν) (φ : k →+* k') :
    (C.mapRingHom φ).IsRepresenting B
      (fun x ↦ (TopPair.ofSubset (B x)).cubicalHomologyMapRingHom φ _ (ν x)) :=
  (CellChainSystem.isRepresenting_iff _ _).2 fun x hx ↦
    ((CellChainSystem.isRepresenting_iff _ _).1 hC x hx).mapRingHom φ

end Representing

end TauCeti
