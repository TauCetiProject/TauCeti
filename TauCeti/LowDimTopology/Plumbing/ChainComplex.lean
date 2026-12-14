/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.LowDimTopology.Plumbing.Grading

/-!
# The cubically graded lattice chain complex

This file assembles the cubical-degree pieces of the plumbing chain module into an
`ℕ`-indexed chain complex. In degree `q` its object is the free submodule supported on
`q`-dimensional plumbing cubes, and its differential is the restriction of Némethi's weighted
lattice differential from degree `q + 1` to degree `q`.

The degreewise square-zero result from `Grading.lean` is exactly the compatibility required by
Mathlib's `ChainComplex.of`. Consequently the standard homology API for homological complexes is
available without introducing a parallel quotient construction. The homology in cubical degree
`q` is named `latticeChainHomology`.

## Main definitions

* `TauCeti.PlumbingGraph.latticeChainComplex`: the cubically graded lattice chain complex over
  `𝔽₂[U]`.
* `TauCeti.PlumbingGraph.latticeChainHomology`: its homology in a specified cubical degree.
* `TauCeti.PlumbingGraph.latticeChainMap`: the chain map given by an `𝔽₂[U]`-linear map of
  plumbing chains which preserves the cubical degree and commutes with the lattice differentials.
* `TauCeti.PlumbingGraph.latticeChainHomotopy`: the homotopy between two such chain maps given by
  an `𝔽₂[U]`-linear map raising the cubical degree by one.

## References

The cubical chain complex is the complex of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3.
-/

public section

namespace TauCeti

open CategoryTheory

namespace PlumbingGraph

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The cubically graded lattice chain complex of a plumbing graph and a characteristic
covector. Its degree-`q` object consists of chains supported on `q`-dimensional cubes. -/
noncomputable def latticeChainComplex
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    ChainComplex (ModuleCat PlumbingCoefficient) ℕ :=
  ChainComplex.of
    (fun q => ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V q))
    (fun q => ModuleCat.ofHom (R := PlumbingCoefficient) (P.latticeDifferentialDegree k q))
    fun q => by
      rw [← ModuleCat.ofHom_comp, P.latticeDifferentialDegree_comp k q,
        ModuleCat.ofHom_zero]

/-- The object in cubical degree `q` is the submodule of chains supported on
`q`-dimensional cubes. -/
@[simp]
theorem latticeChainComplex_X
    (P : PlumbingGraph V) (k : P.characteristicVectors) (q : ℕ) :
    (P.latticeChainComplex k).X q =
      ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V q) := by
  unfold latticeChainComplex
  exact congrFun (ChainComplex.of_X _ _ _) q

-- `ChainComplex.of_X` identifies definitionally equal objects; proof irrelevance normalizes its
-- equality proof so that the explicit transports in the public differential formula reduce.
private theorem latticeChainComplex_X_proof_eq_rfl (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) :
    P.latticeChainComplex_X k q = rfl :=
  Subsingleton.elim _ _

/-- The differential of the full lattice chain complex, expressed with the transports from its
public degree-object formula. -/
@[simp]
theorem latticeChainComplex_d
    (P : PlumbingGraph V) (k : P.characteristicVectors) (q : ℕ) :
    (P.latticeChainComplex k).d (q + 1) q =
      eqToHom (P.latticeChainComplex_X k (q + 1)) ≫
        ModuleCat.ofHom (P.latticeDifferentialDegree k q) ≫
          eqToHom (P.latticeChainComplex_X k q).symm := by
  rw [P.latticeChainComplex_X_proof_eq_rfl k (q + 1),
    P.latticeChainComplex_X_proof_eq_rfl k q]
  unfold latticeChainComplex
  simp only [ChainComplex.of_d, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The characteristic-two lattice homology in cubical degree `q`, obtained from Mathlib's
canonical homology object of the graded lattice chain complex. -/
noncomputable def latticeChainHomology
    (P : PlumbingGraph V) (k : P.characteristicVectors) (q : ℕ) :
    ModuleCat PlumbingCoefficient :=
  (P.latticeChainComplex k).homology q

/-- Degreewise lattice homology is the canonical homology object of the cubically graded lattice
chain complex. -/
@[simp]
theorem latticeChainHomology_def
    (P : PlumbingGraph V) (k : P.characteristicVectors) (q : ℕ) :
    P.latticeChainHomology k q = (P.latticeChainComplex k).homology q :=
  (rfl)

/-! ### Chain maps and homotopies from maps of plumbing chains -/

section Maps

variable {W : Type u} [DecidableEq W] [Fintype W] {P : PlumbingGraph V}
  {k : P.characteristicVectors} {Q : PlumbingGraph W} {l : Q.characteristicVectors}

/-- An `𝔽₂[U]`-linear map of plumbing chains which preserves the cubical degree and commutes with
the lattice differentials, as a morphism of lattice chain complexes. Its degree-`q` component is
the restriction of the map to the chains of cubical degree `q`
(`TauCeti.PlumbingGraph.coe_latticeChainMap_f_apply`). -/
noncomputable def latticeChainMap (f : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W)
    (hf : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W q).comap f)
    (hd : Q.latticeDifferential l ∘ₗ f = f ∘ₗ P.latticeDifferential k) :
    P.latticeChainComplex k ⟶ Q.latticeChainComplex l :=
  ChainComplex.ofHom (fun q => ModuleCat.ofHom (f.restrict (hf q))) fun q => by
    simp only [latticeChainComplex, ChainComplex.of_d, ← ModuleCat.ofHom_comp]
    refine congrArg ModuleCat.ofHom (LinearMap.ext fun c => Subtype.ext ?_)
    simpa using LinearMap.congr_fun hd (c : PlumbingChain V)

/-- The degree-`q` component of `TauCeti.PlumbingGraph.latticeChainMap` applies the underlying map
of plumbing chains. -/
@[simp]
theorem coe_latticeChainMap_f_apply
    (f : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W)
    (hf : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W q).comap f)
    (hd : Q.latticeDifferential l ∘ₗ f = f ∘ₗ P.latticeDifferential k) (q : ℕ)
    (c : (P.latticeChainComplex k).X q) :
    (eqToHom (Q.latticeChainComplex_X l q) ((latticeChainMap f hf hd).f q c) :
        PlumbingChain W) =
      f (eqToHom (P.latticeChainComplex_X k q) c : PlumbingChain V) := by
  rw [P.latticeChainComplex_X_proof_eq_rfl k q, Q.latticeChainComplex_X_proof_eq_rfl l q]
  -- In this file the components of `latticeChainComplex` are definitionally `ModuleCat.of` of the
  -- degree parts, and the component of `ChainComplex.ofHom` is the restriction of `f`. Both
  -- `eqToHom`s are of `rfl`, but `eqToHom_refl` does not fire, since the objects agree only up to
  -- unfolding; `simp [latticeChainMap]` gets stuck at exactly these `eqToHom`s.
  rfl

/-- The chain map of the identity of plumbing chains is the identity. -/
@[simp]
theorem latticeChainMap_id :
    latticeChainMap (P := P) (k := k) LinearMap.id (fun _ _ hc => hc)
        (by rw [LinearMap.id_comp, LinearMap.comp_id]) = 𝟙 (P.latticeChainComplex k) := by
  -- In this file the components of `latticeChainComplex` are definitionally `ModuleCat.of` of
  -- the degree parts, on which both sides act as the identity.
  ext q c : 3
  rfl

/-- Chain maps of plumbing chains compose as the underlying maps do. -/
theorem latticeChainMap_comp {X : Type u} [DecidableEq X] [Fintype X] {R : PlumbingGraph X}
    {m : R.characteristicVectors}
    (f : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W)
    (hf : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W q).comap f)
    (hfd : Q.latticeDifferential l ∘ₗ f = f ∘ₗ P.latticeDifferential k)
    (g : PlumbingChain W →ₗ[PlumbingCoefficient] PlumbingChain X)
    (hg : ∀ q, PlumbingChain.degreePart W q ≤ (PlumbingChain.degreePart X q).comap g)
    (hgd : R.latticeDifferential m ∘ₗ g = g ∘ₗ Q.latticeDifferential l) :
    latticeChainMap f hf hfd ≫ latticeChainMap g hg hgd =
      latticeChainMap (g ∘ₗ f) (fun q => (hf q).trans (Submodule.comap_mono (hg q)))
        (by rw [← LinearMap.comp_assoc, hgd, LinearMap.comp_assoc, hfd, LinearMap.comp_assoc]) := by
  -- Both sides restrict `g ∘ f` to the degree parts, which are definitionally the components of
  -- `latticeChainComplex` in this file.
  ext q c : 3
  rfl

/-- **A homotopy of lattice chain maps.** An `𝔽₂[U]`-linear map `H` of plumbing chains raising the
cubical degree by one, with `f = H ∂ + ∂ H + g`, is a homotopy between the chain maps of `f` and
of `g`. -/
noncomputable def latticeChainHomotopy
    {f g : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W}
    {hf : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W q).comap f}
    {hfd : Q.latticeDifferential l ∘ₗ f = f ∘ₗ P.latticeDifferential k}
    {hg : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W q).comap g}
    {hgd : Q.latticeDifferential l ∘ₗ g = g ∘ₗ P.latticeDifferential k}
    (H : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain W)
    (hH : ∀ q, PlumbingChain.degreePart V q ≤ (PlumbingChain.degreePart W (q + 1)).comap H)
    (hfg : ∀ c, f c = H (P.latticeDifferential k c) + Q.latticeDifferential l (H c) + g c) :
    Homotopy (latticeChainMap f hf hfd) (latticeChainMap g hg hgd) where
  hom i j := if h : i + 1 = j then
      ModuleCat.ofHom (H.restrict (hH i)) ≫ eqToHom (congrArg (Q.latticeChainComplex l).X h)
    else 0
  zero i j hij := by
    rw [ComplexShape.down_Rel] at hij
    simp [hij]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      simp only [↓reduceDIte, latticeChainComplex, ChainComplex.of_d, latticeChainMap]
      have key : f.restrict (hf 0) =
          (Q.latticeDifferentialDegree l 0).comp (H.restrict (hH 0)) + g.restrict (hg 0) := by
        refine LinearMap.ext fun c => Subtype.ext ?_
        have h0 : P.latticeDifferential k (c : PlumbingChain V) = 0 :=
          P.latticeDifferential_eq_zero_of_forall_directions_eq_empty k fun C hC =>
            Finset.card_eq_zero.mp ((PlumbingChain.mem_degreePart V 0 _).mp c.property C hC)
        simpa [h0] using hfg c
      rw [key]
      -- Both sides are `ModuleCat.ofHom` of the same linear map: composition and addition in
      -- `ModuleCat` are those of the underlying linear maps, and `eqToHom` of `rfl` is the
      -- identity. The objects are only definitionally `ModuleCat.of` of the degree parts, so the
      -- `ModuleCat.ofHom_comp` and `eqToHom_refl` rewrites do not match syntactically.
      rfl
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [↓reduceDIte, latticeChainComplex, ChainComplex.of_d, latticeChainMap]
      have key : f.restrict (hf (n + 1)) =
          (H.restrict (hH n)).comp (P.latticeDifferentialDegree k n) +
            (Q.latticeDifferentialDegree l (n + 1)).comp (H.restrict (hH (n + 1))) +
              g.restrict (hg (n + 1)) :=
        LinearMap.ext fun c => Subtype.ext (by simpa using hfg c)
      rw [key]
      -- As in degree zero, both sides are `ModuleCat.ofHom` of the same linear map.
      rfl

end Maps

end PlumbingGraph

end TauCeti
