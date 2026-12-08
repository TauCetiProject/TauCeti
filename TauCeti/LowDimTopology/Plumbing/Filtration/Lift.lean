/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Filtration.Cubical

/-!
# Lifting weight-filtered cubical maps to the lattice complex

The lattice complex of a plumbing graph `P` and a characteristic covector `k` is, as an
`𝔽₂[U]`-module with its differential, the direct sum of the cubical chain complexes of the sublevel
sets `S_n`, with `U` the inclusions `S_n ⊆ S_{n + 1}`
(`TauCeti.LowDimTopology.Plumbing.Filtration.Cubical`). So a map of cubical chains over `𝔽₂` which
sends every sublevel set `S_n(P, k)` into a sublevel set `S_{n + κ}(Q, l)`, for a fixed shift `κ`,
induces an `𝔽₂[U]`-linear map of lattice complexes. This file builds that map and its calculus.

**The lift.** For an `𝔽₂`-linear map `f` of cubical chains,
`TauCeti.PlumbingGraph.liftCubicalMap P k Q l κ f` sends a cube `C` to the weight-`(w(C) + κ)`
embedding of `f(C)`: each cube `D` of `f(C)` appears with the monomial `U ^ (w(C) + κ - w(D))`. The
filtration hypothesis used throughout is that `f(C)` is a chain on `S_{w(C) + κ}(Q, l)`, so that
these exponents are honest. Under it, the lift of `f` restricts on the weight-`n` part to `f` itself
followed by the weight-`(n + κ)` embedding
(`TauCeti.PlumbingGraph.liftCubicalMap_characteristicWeightEmbedding`).

**Its calculus.** Lifting is additive (`TauCeti.PlumbingGraph.liftCubicalMap_add`), sends the
identity to the identity (`TauCeti.PlumbingGraph.liftCubicalMap_id`), and sends compositions of
filtered maps to compositions, adding the shifts (`TauCeti.PlumbingGraph.liftCubicalMap_comp`). The
lift of the cubical boundary is the lattice differential
(`TauCeti.PlumbingGraph.liftCubicalMap_cubicalBoundary`), so the lift of a filtered cubical chain
map commutes with the lattice differentials
(`TauCeti.PlumbingGraph.latticeDifferential_comp_liftCubicalMap`). Thus cubical chain maps and
cubical chain homotopies of the sublevel complexes, compatible with all the inclusions at once,
become `𝔽₂[U]`-linear chain maps and chain homotopies of lattice complexes. This is how the
cubical homotopy equivalences of Némethi's proof of blow-up invariance act on lattice homology.

## Main definitions

* `TauCeti.PlumbingGraph.liftCubicalMap`: the `𝔽₂[U]`-linear lift of a cubical map with a weight
  shift.

## Main results

* `TauCeti.PlumbingGraph.liftCubicalMap_comp`: lifting turns compositions of filtered maps into
  compositions.
* `TauCeti.PlumbingGraph.liftCubicalMap_cubicalBoundary`: the lattice differential is the lift of
  the cubical boundary.
* `TauCeti.PlumbingGraph.latticeDifferential_comp_liftCubicalMap`: the lift of a filtered cubical
  chain map is a chain map of lattice complexes.
* `TauCeti.PlumbingGraph.liftCubicalMap_mem_degreePart`: the lift shifts cubical degrees as the
  cubical map does.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.11 (the sublevel cube complexes `S_n`)
  and Proposition 3.4.2 (homotopy equivalences of sublevel sets compatible with the inclusions).
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingGraph

variable {V W X : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  [DecidableEq X] [Fintype X]

variable (P : PlumbingGraph V) (k : P.characteristicVectors) (Q : PlumbingGraph W)
  (l : Q.characteristicVectors)

/-- The **lift of a cubical map** with weight shift `κ`: the `𝔽₂[U]`-linear map of lattice
complexes sending a cube `C` to the weight-`(w(C) + κ)` embedding of `f(C)`, so that a cube `D` of
`f(C)` appears with the monomial `U ^ (w(C) + κ - w(D))`. It is meaningful when `f(C)` is a chain on
the sublevel set `S_{w(C) + κ}(Q, l)` for every cube `C`, the hypothesis of the results below. -/
noncomputable def liftCubicalMap (κ : ℤ)
    (f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2) :
    PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W :=
  Finsupp.lsum PlumbingCoefficient fun C =>
    (LinearMap.id : PlumbingCoefficient →ₗ[PlumbingCoefficient] PlumbingCoefficient).smulRight
      (Q.characteristicWeightEmbedding l (C.characteristicWeight P k + κ) (f (Finsupp.single C 1)))

variable {P k Q l}

/-- The lift of a cubical map sends `p C` to `p` times the weight-`(w(C) + κ)` embedding of
`f(C)`. -/
@[simp]
theorem liftCubicalMap_single (κ : ℤ)
    (f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2) (C : PlumbingCube V)
    (p : PlumbingCoefficient) :
    P.liftCubicalMap k Q l κ f (Finsupp.single C p) =
      p • Q.characteristicWeightEmbedding l (C.characteristicWeight P k + κ)
        (f (Finsupp.single C 1)) := by
  rw [liftCubicalMap, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]

/-- Lifting cubical maps is additive. -/
theorem liftCubicalMap_add (κ : ℤ)
    (f g : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2) :
    P.liftCubicalMap k Q l κ (f + g) = P.liftCubicalMap k Q l κ f + P.liftCubicalMap k Q l κ g :=
  Finsupp.lhom_ext fun C p => by simp [smul_add]

/-- The lift of the identity, without weight shift, is the identity. -/
@[simp]
theorem liftCubicalMap_id : P.liftCubicalMap k P k 0 LinearMap.id = LinearMap.id :=
  Finsupp.lhom_ext fun C p => by simp

/-- **The lift of a filtered map on a weight part.** If `f` sends every cube `C` into
`S_{w(C) + κ}(Q, l)`, then on the weight-`n` part of the lattice complex its lift is `f` followed by
the weight-`(n + κ)` embedding. -/
theorem liftCubicalMap_characteristicWeightEmbedding {κ : ℤ}
    {f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2}
    (hf : ∀ C, f (Finsupp.single C 1) ∈ Q.sublevelCubeChains l (C.characteristicWeight P k + κ))
    {n : ℤ} {c : PlumbingCube V →₀ ZMod 2} (hc : c ∈ P.sublevelCubeChains k n) :
    P.liftCubicalMap k Q l κ f (P.characteristicWeightEmbedding k n c) =
      Q.characteristicWeightEmbedding l (n + κ) (f c) := by
  induction hc using sublevelCubeChains_induction with
  | zero => simp
  | add c d _ _ hc hd => simp [hc, hd]
  | single C hC =>
    rw [characteristicWeightEmbedding_single, liftCubicalMap_single, ← X_pow_eq_monomial,
      Q.X_pow_smul_characteristicWeightEmbedding l (hf C)]
    congr 2
    omega

variable {R : PlumbingGraph X} {m : R.characteristicVectors}

/-- **Lifting turns compositions into compositions.** For cubical maps `f` and `g` which send
every cube into the sublevel set of its weight shifted by `κ` and `κ'`, the composite of their lifts
is the lift of `g ∘ f` with shift `κ + κ'`. -/
theorem liftCubicalMap_comp {κ κ' : ℤ}
    {f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2}
    {g : (PlumbingCube W →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube X →₀ ZMod 2}
    (hf : ∀ C, f (Finsupp.single C 1) ∈ Q.sublevelCubeChains l (C.characteristicWeight P k + κ))
    (hg : ∀ D, g (Finsupp.single D 1) ∈ R.sublevelCubeChains m (D.characteristicWeight Q l + κ')) :
    Q.liftCubicalMap l R m κ' g ∘ₗ P.liftCubicalMap k Q l κ f =
      P.liftCubicalMap k R m (κ + κ') (g ∘ₗ f) :=
  Finsupp.lhom_ext fun C p => by
    simp [liftCubicalMap_characteristicWeightEmbedding hg (hf C), add_assoc]

/-- The cubical boundary sends every cube into the sublevel set of its own weight: the faces of a
cube have no larger weight. -/
theorem cubicalBoundary_single_mem_sublevelCubeChains (C : PlumbingCube V) :
    PlumbingCube.cubicalBoundary V (Finsupp.single C 1) ∈
      P.sublevelCubeChains k (C.characteristicWeight P k) := by
  rw [PlumbingCube.cubicalBoundary_single, one_smul]
  exact P.faceSum_mem_sublevelCubeChains k le_rfl

/-- **The lattice differential is the lift of the cubical boundary**, without weight shift: the
`U`-exponent of each face is the drop of the weight. -/
theorem liftCubicalMap_cubicalBoundary :
    P.liftCubicalMap k P k 0 (PlumbingCube.cubicalBoundary V) = P.latticeDifferential k :=
  Finsupp.lhom_ext fun C p => by
    have h := P.latticeDifferential_characteristicWeightEmbedding k
      (single_mem_sublevelCubeChains (le_refl (C.characteristicWeight P k)) (1 : ZMod 2))
    rw [characteristicWeightEmbedding_single, sub_self, Int.toNat_zero, monomial_zero_left,
      map_one] at h
    rw [liftCubicalMap_single, add_zero, ← h, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- **The lift of a filtered cubical chain map is a chain map.** If `f` commutes with the cubical
boundaries and sends every cube `C` into `S_{w(C) + κ}(Q, l)`, its lift commutes with the lattice
differentials. -/
theorem latticeDifferential_comp_liftCubicalMap {κ : ℤ}
    {f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2}
    (hf : ∀ C, f (Finsupp.single C 1) ∈ Q.sublevelCubeChains l (C.characteristicWeight P k + κ))
    (hfd : f ∘ₗ PlumbingCube.cubicalBoundary V = PlumbingCube.cubicalBoundary W ∘ₗ f) :
    Q.latticeDifferential l ∘ₗ P.liftCubicalMap k Q l κ f =
      P.liftCubicalMap k Q l κ f ∘ₗ P.latticeDifferential k := by
  -- The cubical boundaries, in the form of the filtration hypothesis with shift `0`.
  have hP : ∀ C : PlumbingCube V, PlumbingCube.cubicalBoundary V (Finsupp.single C 1) ∈
      P.sublevelCubeChains k (C.characteristicWeight P k + 0) := fun C => by
    rw [add_zero]
    exact cubicalBoundary_single_mem_sublevelCubeChains C
  have hQ : ∀ D : PlumbingCube W, PlumbingCube.cubicalBoundary W (Finsupp.single D 1) ∈
      Q.sublevelCubeChains l (D.characteristicWeight Q l + 0) := fun D => by
    rw [add_zero]
    exact cubicalBoundary_single_mem_sublevelCubeChains D
  rw [← liftCubicalMap_cubicalBoundary, ← liftCubicalMap_cubicalBoundary, liftCubicalMap_comp hf hQ,
    liftCubicalMap_comp hP hf, hfd, zero_add, add_zero]

/-- **The lift shifts cubical degrees as the cubical map does.** If `f` sends every cube of
dimension `q` to a chain of cubes of dimension `q + r`, its lift sends chains of cubical degree `q`
to chains of cubical degree `q + r`. -/
theorem liftCubicalMap_mem_degreePart {κ : ℤ}
    {f : (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube W →₀ ZMod 2} {r : ℕ}
    (hf : ∀ C, ∀ D ∈ (f (Finsupp.single C 1)).support, D.dimension = C.dimension + r) {q : ℕ}
    {c : PlumbingChain V} (hc : c ∈ PlumbingChain.degreePart V q) :
    P.liftCubicalMap k Q l κ f c ∈ PlumbingChain.degreePart W (q + r) := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine Submodule.sum_mem _ fun C hC => ?_
  dsimp only
  rw [liftCubicalMap_single]
  refine Submodule.smul_mem _ _ ((PlumbingChain.mem_degreePart W _ _).mpr fun D hD => ?_)
  rw [Finsupp.mem_support_iff, characteristicWeightEmbedding_apply] at hD
  rw [hf C D (Finsupp.mem_support_iff.mpr fun h => hD (by rw [h, map_zero])),
    (PlumbingChain.mem_degreePart V q c).mp hc C hC]

end PlumbingGraph

end TauCeti
