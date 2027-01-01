/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.HomotopyEquiv
public import TauCeti.Algebra.Homology.Hypercube.Obstruction
public import TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Basic
import Mathlib.Data.Finset.Grade
import TauCeti.Algebra.Homology.Contraction.Linear.HomotopyEquiv
import TauCeti.Algebra.Homology.Contraction.Perturbation.TwoTerm
import TauCeti.LowDimTopology.Plumbing.Cube.Gauge

/-!
# Comparing hypercubes with the oriented lattice complex

The link surgery formula computes the Heegaard Floer homology of a plumbed three-manifold from a
hypercube of chain complexes on the subsets of the vertex set `V` of the graph. When the vertex
complexes contract onto the functions from the lattice `ℤ^V` to `R[[U]]`, with one tower for every
point, homological perturbation replaces the hypercube by one on these modules
(`TauCeti.ChainHypercube.transfer`), to be compared with the completed oriented lattice complex
(`TauCeti.PlumbingCube.completedSignedWeightedHypercube`). Two questions remain. Along the edges, a
map between towers is known only up to units, in particular up to sign when the coefficients are
integral. And the transferred hypercube can have higher arrows, along the diagonals of the faces of
dimension at least two, which the lattice complex does not have. This file answers the first
question and reduces the second one to the arrows of odd length at least three. It does not
construct surgery hypercubes: these enter as an arbitrary hypercube satisfying the stated
hypotheses.

**The units do not matter.** Say that a hypercube has unit face maps
(`TauCeti.PlumbingCube.HasUnitFaceMaps`) when its edge maps are the lower and upper face maps of the
lattice complex, with the correct powers of `U`, multiplied by arbitrary units of `R[[U]]`. If its
vertex differentials vanish, then the hypercube relation on the squares says that the quotients of
these units by the signs of the lattice complex form a cocycle on the cubes of `ℤ^V`, and every such
cocycle is a coboundary (`TauCeti.PlumbingCube.isFaceCocycle_iff_exists`). So rescaling the cubes by
units carries the edge maps to those of the lattice complex
(`TauCeti.PlumbingCube.HasUnitFaceMaps.exists_arrow_comp_rescale_eq`). In particular any two
coherent choices of integral signs in the edge maps are related by changing the signs of cubes.

**The higher arrows are the obstructions.** The rescaling is a family of vertex maps to the lattice
hypercube without higher components. Its obstruction to being a map of hypercubes
(`TauCeti.ChainHypercube.homObstruction`) vanishes along the edges, and in general is minus the
rescaled arrow (`TauCeti.PlumbingCube.HasUnitFaceMaps.exists_homObstruction_rescale_eq`). When there
are no higher arrows the two hypercubes are homotopy equivalent
(`TauCeti.PlumbingCube.HasUnitFaceMaps.exists_homotopyEquiv`).

**Parity.** If the hypercube and the contractions are graded modulo two and the towers lie in even
degree, the transferred arrows of even length vanish
(`TauCeti.ChainHypercube.IsGraded.arrow_eq_zero_of_even`). So the total complex is homotopy
equivalent to the lattice complex as soon as the transferred arrows of odd length at least three
vanish (`TauCeti.PlumbingCube.nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary`). For at
most two vertices there are none, which gives the comparison over every coefficient ring, for
instance over `ℤ[[U]]`, without a hypothesis on signs or on higher arrows
(`PlumbingCube.nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary_of_card_le_two`, in the
namespace `TauCeti`).
For the weight of a plumbing graph the longest arrow is no obstruction either, so that three
vertices are allowed: see `TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Diagonal`.

**Contracting the lattice complex.** If the lattice complex contracts onto some complex, by a
homotopy raising the dimension of the cubes by at most one and with an inclusion taking values in
the chains on the cubes of dimension at most one, then the higher arrows, which lower the dimension
by at least two, are a perturbation which does not change the homotopy type
(`TauCeti.PlumbingCube.HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction`).

## Main definitions

* `TauCeti.PlumbingCube.HasUnitFaceMaps`: the edge maps of a hypercube are the face maps multiplied
  by units.
* `TauCeti.PlumbingCube.rescale`: the rescaling of the chains at a vertex by units indexed by the
  cubes.
* `TauCeti.PlumbingCube.rescaledVertexEquiv`: the identification of the completed chains with the
  total module of a hypercube on the lattice, rescaled by units.

## Main results

* `TauCeti.PlumbingCube.HasUnitFaceMaps.exists_arrow_comp_rescale_eq`: the unit coefficients of the
  edge maps are unique up to rescaling the cubes.
* `TauCeti.PlumbingCube.HasUnitFaceMaps.exists_homObstruction_rescale_eq`: the obstructions of the
  leading comparison with the lattice hypercube are the higher arrows.
* `TauCeti.PlumbingCube.HasUnitFaceMaps.exists_homotopyEquiv`: a hypercube with unit face maps and
  no other arrows is homotopy equivalent to the lattice hypercube.
* `TauCeti.PlumbingCube.conj_total_sub_apply_eq_zero`: after rescaling, the total differential of
  a hypercube with unit face maps and no vertex differentials differs from the lattice differential
  by terms lowering the dimension of the cubes by at least two.
* `TauCeti.PlumbingCube.HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction`: such a
  hypercube has the homotopy type of the lattice complex, whatever its higher arrows, as soon as the
  lattice complex contracts onto some complex, by a homotopy raising the dimension of the cubes by
  at most one and with an inclusion taking values in the chains on cubes of dimension at most one.
* `TauCeti.PlumbingCube.nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary`: the
  comparison for hypercubes contracting onto the lattice.
* `PlumbingCube.nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary_of_card_le_two`, in the
  namespace `TauCeti`: the comparison for at most two vertices.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison over `𝔽₂[[U]]` for plumbing
  trees, through the vanishing of the higher transferred arrows).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the link surgery hypercube).
* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. Res. Inst. Math. Sci.
  **44** (2008), [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3 (the oriented lattice
  complex).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace PlumbingCube

/-! ### Hypercubes whose edge maps have unit face coefficients -/

section UnitFaceMaps

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

/-- A hypercube `H` on the completed chains of the lattice `ℤ^V` has **unit face maps** with the
coefficients `a` and `b`, for the cube weight `w`, when its arrow along every edge from `S` to
`S ∪ {v}` is the sum of the lower and the upper face map in the direction `v`, with the powers of
`U` given by the drops of the weight `w`, multiplied by the units `a v C` and `b v C` of `R[[U]]`:
the component at `y` of the image of `f` is

`a v C * U ^ (w C - w D) * f(y) + b v C' * U ^ (w C' - w D) * f(y - E_v)`,

where `D = (y, V ∖ (S ∪ {v}))` is the lower face of the cube `C = (y, V ∖ S)` and the upper face of
the cube `C' = (y - E_v, V ∖ S)` in the direction `v`. Nothing is required of the other arrows. -/
def HasUnitFaceMaps (w : PlumbingCube V → ℤ)
    (H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R)
    (a b : V → PlumbingCube V → (PowerSeries R)ˣ) : Prop :=
  ∀ ⦃S : Finset V⦄ ⦃v : V⦄, v ∉ S → ∀ (f : (V → ℤ) → PowerSeries R) (y : V → ℤ),
    H.arrow S (insert v S) f y =
      (a v ⟨y, Sᶜ⟩ : PowerSeries R) *
          (PowerSeries.X ^ (w ⟨y, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat * f y) +
        (b v ⟨y - Pi.single v 1, Sᶜ⟩ : PowerSeries R) *
          (PowerSeries.X ^ (w ⟨y - Pi.single v 1, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat *
            f (y - Pi.single v 1))

/-- The defining formula of `TauCeti.PlumbingCube.HasUnitFaceMaps`. -/
theorem hasUnitFaceMaps_iff {w : PlumbingCube V → ℤ}
    {H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
    {a b : V → PlumbingCube V → (PowerSeries R)ˣ} :
    HasUnitFaceMaps w H a b ↔
      ∀ ⦃S : Finset V⦄ ⦃v : V⦄, v ∉ S → ∀ (f : (V → ℤ) → PowerSeries R) (y : V → ℤ),
        H.arrow S (insert v S) f y =
          (a v ⟨y, Sᶜ⟩ : PowerSeries R) *
              (PowerSeries.X ^ (w ⟨y, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat * f y) +
            (b v ⟨y - Pi.single v 1, Sᶜ⟩ : PowerSeries R) *
              (PowerSeries.X ^ (w ⟨y - Pi.single v 1, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat *
                f (y - Pi.single v 1)) :=
  Iff.rfl

/-- The rescaling of the completed chains at the vertex `S` by units `g C` indexed by the cubes: the
value at `y` is multiplied by `g (y, V ∖ S)`. -/
def rescale (g : PlumbingCube V → (PowerSeries R)ˣ) (S : Finset V) :
    ((V → ℤ) → PowerSeries R) ≃ₗ[PowerSeries R] ((V → ℤ) → PowerSeries R) :=
  LinearEquiv.piCongrRight fun y ↦ LinearEquiv.smulOfUnit (g ⟨y, Sᶜ⟩)

@[simp]
theorem rescale_apply (g : PlumbingCube V → (PowerSeries R)ˣ) (S : Finset V)
    (f : (V → ℤ) → PowerSeries R) (y : V → ℤ) : rescale g S f y = g ⟨y, Sᶜ⟩ * f y :=
  (rfl)

@[simp]
theorem rescale_symm_apply (g : PlumbingCube V → (PowerSeries R)ˣ) (S : Finset V)
    (f : (V → ℤ) → PowerSeries R) (y : V → ℤ) :
    (rescale g S).symm f y = (↑(g ⟨y, Sᶜ⟩)⁻¹ : PowerSeries R) * f y :=
  (rfl)

variable {w : PlumbingCube V → ℤ}
  {H H' : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
  {a b a' b' : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- Cancelling the common power of `U` of the two paths from a cube of weight `c` to a face of
weight `e`, through faces of weights `d` and `d'`. -/
private theorem mul_add_mul_eq_zero_of_X_pow {p q p' q' : PowerSeries R} {c d d' e : ℤ}
    (hd : d ≤ c) (he : e ≤ d) (hd' : d' ≤ c) (he' : e ≤ d')
    (h : p * (PowerSeries.X ^ (d - e).toNat * (q * PowerSeries.X ^ (c - d).toNat)) +
      p' * (PowerSeries.X ^ (d' - e).toNat * (q' * PowerSeries.X ^ (c - d').toNat)) = 0) :
    q * p + q' * p' = 0 := by
  have hpow {d : ℤ} (hd : d ≤ c) (he : e ≤ d) : (PowerSeries.X : PowerSeries R) ^ (c - e).toNat =
      PowerSeries.X ^ (d - e).toNat * PowerSeries.X ^ (c - d).toNat := by
    rw [← pow_add]
    congr 1
    omega
  apply PowerSeries.X_pow_mul_cancel (k := (c - e).toNat)
  rw [mul_zero, ← h, mul_add]
  nth_rw 1 [hpow hd he]
  rw [hpow hd' he']
  ring

/-- Face monotonicity, for the cubes whose directions are the complements of `T` and `T ∪ {t}`. -/
private theorem le_of_isFaceMonotone (hw : IsFaceMonotone w) {T : Finset V} {t : V} (ht : t ∉ T)
    (y : V → ℤ) :
    w ⟨y, (insert t T)ᶜ⟩ ≤ w ⟨y, Tᶜ⟩ ∧ w ⟨y + Pi.single t 1, (insert t T)ᶜ⟩ ≤ w ⟨y, Tᶜ⟩ := by
  have h := (isFaceMonotone_iff w).1 hw ⟨y, Tᶜ⟩ t (mem_compl.2 ht)
  rwa [lowerFace_mk, upperFace_mk, ← compl_insert] at h

/-- The indicator of a point of the lattice vanishes at the points which differ from it by a unit
vector, or by the sum or difference of two different ones. -/
private theorem single_apply_eq_zero {u v : V} (huv : u ≠ v) (x : V → ℤ) :
    let δ : (V → ℤ) → PowerSeries R := Pi.single x 1
    δ (x + Pi.single u 1) = 0 ∧ δ (x - Pi.single u 1) = 0 ∧
      δ (x + Pi.single u 1 - Pi.single v 1) = 0 ∧ δ (x + Pi.single u 1 + Pi.single v 1) = 0 ∧
        δ (x - Pi.single u 1 - Pi.single v 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Pi.single_eq_of_ne (fun h ↦ by simpa [huv] using congr_fun h u) _

/-- **The relations of a square.** If the edge maps of a hypercube with zero vertex differentials
have the unit face coefficients `a` and `b`, then the two products of the coefficients along the
two paths from a cube to each of its faces of codimension two add up to zero. -/
private theorem HasUnitFaceMaps.add_eq_zero (hw : IsFaceMonotone w)
    (h : HasUnitFaceMaps w H a b)
    (h₀ : ∀ S, H.arrow S S = 0) {C : PlumbingCube V} {u v : V} (hu : u ∈ C.directions)
    (hv : v ∈ C.directions) (huv : u ≠ v) :
    (a u C * a v (C.lowerFace u hu) + a v C * a u (C.lowerFace v hv) : PowerSeries R) = 0 ∧
      (b u C * a v (C.upperFace u hu) + a v C * b u (C.lowerFace v hv) : PowerSeries R) = 0 ∧
      (b u C * b v (C.upperFace u hu) + b v C * b u (C.upperFace v hv) : PowerSeries R) = 0 := by
  obtain ⟨x, E⟩ := C
  obtain ⟨S, rfl⟩ : ∃ S : Finset V, E = Sᶜ := ⟨Eᶜ, (compl_compl E).symm⟩
  have huS : u ∉ S := by simpa using hu
  have hvS : v ∉ S := by simpa using hv
  have hvu : v ∉ insert u S := by simp [huv.symm, hvS]
  have huv' : u ∉ insert v S := by simp [huv, huS]
  have hrel (y : V → ℤ) :
      H.arrow (insert u S) (insert v (insert u S)) (H.arrow S (insert u S) (Pi.single x 1)) y +
        H.arrow (insert v S) (insert u (insert v S)) (H.arrow S (insert v S) (Pi.single x 1)) y =
          0 := by
    have h := LinearMap.congr_fun (H.arrow_comp_arrow_add_arrow_comp_arrow_of_insert_insert
      huS hvS huv (h₀ _) (h₀ _)) (Pi.single x 1)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [Finset.insert_comm v u, ← Pi.add_apply, h, Pi.zero_apply]
  have hle {T : Finset V} {t : V} (ht : t ∉ T) (y : V → ℤ) := le_of_isFaceMonotone hw ht y
  have hle' := hle huv'
  simp only [h hvu, h huv', h huS, h hvS] at hrel
  simp only [Finset.insert_comm u v S] at hrel hle'
  simp only [lowerFace_mk, upperFace_mk, ← compl_insert]
  obtain ⟨hu₁, hu₂, hu₃, hu₄, hu₅⟩ := single_apply_eq_zero (R := R) huv x
  obtain ⟨hv₁, hv₂, -, -, hv₅⟩ := single_apply_eq_zero (R := R) huv.symm x
  have e₀ (y z : V → ℤ) : y + z - z = y := add_sub_cancel_right y z
  have e₁ : x + Pi.single u 1 + Pi.single v 1 - Pi.single u 1 = x + Pi.single v 1 := by abel
  have e₂ : x + Pi.single u 1 - Pi.single v 1 - Pi.single u 1 = x - Pi.single v 1 := by abel
  -- Evaluate the relation on the indicator of `x` at the three corners.
  refine ⟨?_, ?_, ?_⟩
  · refine mul_add_mul_eq_zero_of_X_pow (hle huS x).1 (hle hvu x).1 (hle hvS x).1
      (hle' x).1 ?_
    simpa only [Pi.single_eq_same, hu₂, hu₅, hv₂, hv₅, mul_zero, add_zero, mul_one] using hrel x
  · refine mul_add_mul_eq_zero_of_X_pow (hle huS x).2 (hle hvu _).1 (hle hvS x).1
      (hle' x).2 ?_
    have h := hrel (x + Pi.single u 1)
    rw [hu₁] at h
    simpa only [Pi.single_eq_same, e₀, e₂, hu₃, hv₂, mul_zero, add_zero, zero_add, mul_one] using h
  · refine mul_add_mul_eq_zero_of_X_pow (hle huS x).2 (hle hvu _).2 (hle hvS x).2
      (add_right_comm x _ _ ▸ (hle' _).2) ?_
    have h := hrel (x + Pi.single u 1 + Pi.single v 1)
    rw [hu₄] at h
    simpa only [Pi.single_eq_same, e₀, e₁, hu₁, hv₁, mul_zero, add_zero, zero_add, mul_one] using h

/-- If `p q + r s = 0` and `p' q' + r' s' = 0` for units, then the quotients of the factors have the
same products. -/
private theorem div_mul_div_eq_of_add_eq_zero {A : Type*} [CommRing A] {p q r s p' q' r' s' : Aˣ}
    (h : (p * q + r * s : A) = 0) (h' : (p' * q' + r' * s' : A) = 0) :
    p / p' * (q / q') = r / r' * (s / s') := by
  have key {p q r s : Aˣ} (h : (p * q + r * s : A) = 0) : p * q = -(r * s) :=
    Units.ext (by simpa using eq_neg_of_add_eq_zero_left h)
  rw [div_mul_div_comm, div_mul_div_comm, key h, key h', neg_div_neg_eq]

/-- **The unit face coefficients of a hypercube are unique up to rescaling the cubes.** Let `H` and
`H'` be hypercubes with zero vertex differentials on the completed chains of the lattice `ℤ^V`,
whose edge maps are the face maps for the same face-monotone weight multiplied by units `a`, `b`
and `a'`, `b'`. Then there are units `g C`, for the cubes `C`, such that rescaling by `g`
intertwines the edge maps of `H` and `H'`. No relation between the units of the two hypercubes is
assumed, and the arrows of `H` and `H'` between vertices which are not joined by an edge play no
role in the conclusion. -/
theorem HasUnitFaceMaps.exists_arrow_comp_rescale_eq (hw : IsFaceMonotone w)
    (h : HasUnitFaceMaps w H a b) (h₀ : ∀ S, H.arrow S S = 0) (h' : HasUnitFaceMaps w H' a' b')
    (h₀' : ∀ S, H'.arrow S S = 0) :
    ∃ g : PlumbingCube V → (PowerSeries R)ˣ, ∀ ⦃S T : Finset V⦄, S ⋖ T →
      H'.arrow S T ∘ₗ (rescale g S).toLinearMap = (rescale g T).toLinearMap ∘ₗ H.arrow S T := by
  -- The quotients of the coefficients form a face cocycle, by the relations of the squares.
  have hcocycle : IsFaceCocycle (fun v C ↦ a v C / a' v C) (fun v C ↦ b v C / b' v C) := by
    refine ⟨fun C u v hu hv huv ↦ ?_, fun C u v hu hv huv ↦ ?_, fun C u v hu hv huv ↦ ?_⟩ <;>
      obtain ⟨h₁, h₂, h₃⟩ := h.add_eq_zero hw h₀ hu hv huv <;>
      obtain ⟨h₁', h₂', h₃'⟩ := h'.add_eq_zero hw h₀' hu hv huv
    · exact div_mul_div_eq_of_add_eq_zero h₁ h₁'
    · exact div_mul_div_eq_of_add_eq_zero h₂ h₂'
    · exact div_mul_div_eq_of_add_eq_zero h₃ h₃'
  obtain ⟨g, hg⟩ := isFaceCocycle_iff_exists.1 hcocycle
  have hcoe {p p' x y : (PowerSeries R)ˣ} (h : p / p' * x = y) :
      (p' * y : PowerSeries R) = x * p := by
    rw [← h]
    norm_cast
    rw [← mul_assoc, mul_div_cancel, mul_comm]
  refine ⟨g, fun S T hST ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := covBy_iff_exists_insert.1 hST
  refine LinearMap.ext fun f ↦ funext fun y ↦ ?_
  have hlower := hcoe (hg ⟨y, Sᶜ⟩ v (mem_compl.2 hv)).1
  have hupper := hcoe (hg ⟨y - Pi.single v 1, Sᶜ⟩ v (mem_compl.2 hv)).2
  rw [lowerFace_mk, ← compl_insert] at hlower
  rw [upperFace_mk, ← compl_insert, sub_add_cancel] at hupper
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rescale_apply, h hv, h' hv]
  linear_combination
    (PowerSeries.X ^ (w ⟨y, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat * f y) * hlower +
      (PowerSeries.X ^ (w ⟨y - Pi.single v 1, Sᶜ⟩ - w ⟨y, (insert v S)ᶜ⟩).toNat *
        f (y - Pi.single v 1)) * hupper

end UnitFaceMaps

/-! ### Comparison with the oriented hypercube of a weight -/

section Comparison

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] {w : PlumbingCube V → ℤ}
  {H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- **The edge maps of the oriented lattice hypercube are unit face maps**, with the coefficients
`(-1) ^ i` for the lower and `-(-1) ^ i` for the upper face of a cube in the direction in position
`i`. -/
theorem hasUnitFaceMaps_completedSignedWeightedHypercube (hw : IsFaceMonotone w) :
    HasUnitFaceMaps w (completedSignedWeightedHypercube R w hw)
      (fun v C ↦ (-1) ^ C.directionIndex v) fun v C ↦ -(-1) ^ C.directionIndex v := by
  intro S v hv f y
  rw [arrow_completedSignedWeightedHypercube_insert_apply hw hv]
  simp only [directionIndex_mk, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
  ring

/-- Rescaling the cubes by units `g C` which intertwine the edge maps of a hypercube `H` with those
of the oriented hypercube of the weight gives a family of components, without higher components,
whose obstruction to being a map of hypercubes vanishes along every edge, and in general is minus
the arrow of `H`, rescaled. -/
theorem homObstruction_rescale_eq (hw : IsFaceMonotone w) {g : PlumbingCube V → (PowerSeries R)ˣ}
    (hg : ∀ ⦃S T : Finset V⦄, S ⋖ T →
      (completedSignedWeightedHypercube R w hw).arrow S T ∘ₗ (rescale g S).toLinearMap =
        (rescale g T).toLinearMap ∘ₗ H.arrow S T) (S T : Finset V) :
    ChainHypercube.homObstruction H (completedSignedWeightedHypercube R w hw)
        (fun S T ↦ if S = T then (rescale g S).toLinearMap else 0) S T =
      if S ⋖ T then 0 else -((rescale g T).toLinearMap ∘ₗ H.arrow S T) := by
  have hsum : ChainHypercube.homObstruction H (completedSignedWeightedHypercube R w hw)
      (fun S T ↦ if S = T then (rescale g S).toLinearMap else 0) S T =
        (completedSignedWeightedHypercube R w hw).arrow S T ∘ₗ (rescale g S).toLinearMap -
          (rescale g T).toLinearMap ∘ₗ H.arrow S T := by
    rw [ChainHypercube.homObstruction_def,
      Fintype.sum_eq_single S fun U hU ↦ by simp [hU.symm],
      Fintype.sum_eq_single T fun U hU ↦ by simp [hU]]
    simp
  rw [hsum]
  split_ifs with hST
  · rw [hg hST, sub_self]
  · rw [arrow_completedSignedWeightedHypercube_eq_zero_of_not_covBy hw hST, LinearMap.zero_comp,
      zero_sub]

/-- **The obstructions of the leading comparison are the higher arrows.** Let `H` be a hypercube
with zero vertex differentials and unit face maps for a face-monotone weight. Then there are units
`g C`, for the cubes `C`, such that the family with the components `rescale g S` at the vertices `S`
and no higher components has zero obstruction to being a map of hypercubes from `H` to the oriented
hypercube of the weight along every edge, and in general the obstruction is minus the arrow of `H`,
rescaled. So this leading comparison is a map of hypercubes exactly when `H` has no higher
arrows. -/
theorem HasUnitFaceMaps.exists_homObstruction_rescale_eq (hw : IsFaceMonotone w)
    (h : HasUnitFaceMaps w H a b) (h₀ : ∀ S, H.arrow S S = 0) :
    ∃ g : PlumbingCube V → (PowerSeries R)ˣ, ∀ S T : Finset V,
      ChainHypercube.homObstruction H (completedSignedWeightedHypercube R w hw)
          (fun S T ↦ if S = T then (rescale g S).toLinearMap else 0) S T =
        if S ⋖ T then 0 else -((rescale g T).toLinearMap ∘ₗ H.arrow S T) := by
  obtain ⟨g, hg⟩ := h.exists_arrow_comp_rescale_eq hw h₀
    (hasUnitFaceMaps_completedSignedWeightedHypercube hw)
    (arrow_completedSignedWeightedHypercube_self hw)
  exact ⟨g, homObstruction_rescale_eq hw hg⟩

/-- **A hypercube with unit face maps and no other arrows is the oriented hypercube of the weight**:
there is a homotopy equivalence of hypercubes whose component at every vertex is the rescaling of
the cubes by units. So the complex of the cubes does not depend on the choice of the signs, or more
generally of the units, in its edge maps. -/
theorem HasUnitFaceMaps.exists_homotopyEquiv (hw : IsFaceMonotone w) (h : HasUnitFaceMaps w H a b)
    (h₀ : ∀ S T, ¬S ⋖ T → H.arrow S T = 0) :
    ∃ (g : PlumbingCube V → (PowerSeries R)ˣ)
      (E : ChainHypercube.HomotopyEquiv H (completedSignedWeightedHypercube R w hw)),
      ∀ S, E.hom.arrow S S = (rescale g S).toLinearMap := by
  have hself (S : Finset V) : H.arrow S S = 0 := h₀ S S fun h ↦ h.lt.ne rfl
  obtain ⟨g, hg⟩ := h.exists_homObstruction_rescale_eq hw hself
  obtain ⟨F, hF⟩ := (ChainHypercube.exists_hom_arrow_eq_iff (H := H)
    (H' := completedSignedWeightedHypercube R w hw)
    (f := fun S T ↦ if S = T then (rescale g S).toLinearMap else 0)
    fun S T hST ↦ ite_eq_right fun h ↦ hST h.subset).2 fun S T ↦ by
      rw [hg]
      split_ifs with hST
      · rfl
      · rw [h₀ S T hST, LinearMap.comp_zero, neg_zero]
  have hFself (S : Finset V) : F.arrow S S = (rescale g S).toLinearMap := by simp [hF]
  obtain ⟨E, rfl⟩ := ChainHypercube.HomotopyEquiv.exists_hom_eq_of_linearEquiv F _ hFself
  exact ⟨g, E, hFself⟩

end Comparison

/-! ### Perturbing away the higher arrows -/

section Rescaled

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] {w : PlumbingCube V → ℤ}
  {H : ChainHypercube (PowerSeries R) fun _ : Finset V ↦ (V → ℤ) → PowerSeries R}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- The identification of the completed chains with the total module of a hypercube on the lattice,
rescaled by units: the coefficient at the cube `C` is divided by `g C`. -/
def rescaledVertexEquiv (g : PlumbingCube V → (PowerSeries R)ˣ) :
    (PlumbingCube V → PowerSeries R) ≃ₗ[PowerSeries R]
      ((S : Finset V) → (V → ℤ) → PowerSeries R) :=
  (completedChainVertexEquiv V R).trans (LinearEquiv.piCongrRight fun S ↦ (rescale g S).symm)

@[simp]
theorem rescaledVertexEquiv_apply (g : PlumbingCube V → (PowerSeries R)ˣ)
    (f : PlumbingCube V → PowerSeries R) (S : Finset V) (y : V → ℤ) :
    rescaledVertexEquiv g f S y = (↑(g ⟨y, Sᶜ⟩)⁻¹ : PowerSeries R) * f ⟨y, Sᶜ⟩ := by
  simp [rescaledVertexEquiv, rescale_symm_apply]

@[simp]
theorem rescaledVertexEquiv_symm_apply (g : PlumbingCube V → (PowerSeries R)ˣ)
    (f : (S : Finset V) → (V → ℤ) → PowerSeries R) (C : PlumbingCube V) :
    (rescaledVertexEquiv g).symm f C = g C * f C.directionsᶜ C.base := by
  simp [rescaledVertexEquiv, rescale_apply]

/-- If a rescaling matches the edge maps of a hypercube on the lattice without vertex differentials
with those of the lattice complex, it carries the total differential to the lattice differential up
to terms which lower the dimension of the cubes by at least two: the difference vanishes at the
cubes of dimension at least `q` on the chains supported on the cubes of dimension less than
`q + 2`. -/
theorem conj_total_sub_apply_eq_zero (hw : IsFaceMonotone w)
    (h₀ : ∀ S, H.arrow S S = 0) {g : PlumbingCube V → (PowerSeries R)ˣ}
    (hg : ∀ ⦃S T : Finset V⦄, S ⋖ T →
      (completedSignedWeightedHypercube R w hw).arrow S T ∘ₗ (rescale g S).toLinearMap =
        (rescale g T).toLinearMap ∘ₗ H.arrow S T)
    {q : ℕ} {f : PlumbingCube V → PowerSeries R} (hf : ∀ C, q + 2 ≤ #C.directions → f C = 0)
    {C : PlumbingCube V} (hC : q ≤ #C.directions) :
    ((rescaledVertexEquiv g).symm.conj H.total - completedSignedWeightedBoundary R w) f C = 0 := by
  obtain ⟨T, y, rfl⟩ : ∃ T y, C = ⟨y, Tᶜ⟩ := ⟨C.directionsᶜ, C.base, by simp⟩
  set L := completedSignedWeightedHypercube R w hw
  have h₁ : (rescaledVertexEquiv g).symm.conj H.total f ⟨y, Tᶜ⟩ =
      ∑ S, rescale g T (H.arrow S T
        ((rescale g S).symm (completedChainVertexEquiv V R f S))) y := by
    simp [rescaledVertexEquiv, LinearEquiv.conj_apply_apply, mul_sum]
  have h₂ : completedSignedWeightedBoundary R w f ⟨y, Tᶜ⟩ =
      ∑ S, L.arrow S T (completedChainVertexEquiv V R f S) y := by
    rw [← completedChainVertexEquiv_apply (completedSignedWeightedBoundary R w f),
      ← total_completedSignedWeightedHypercube_completedChainVertexEquiv hw,
      ChainHypercube.total_apply, Finset.sum_apply]
  rw [LinearMap.sub_apply, Pi.sub_apply, h₁, h₂, ← sum_sub_distrib]
  refine sum_eq_zero fun S _ ↦ ?_
  by_cases hST : S ⋖ T
  · have := LinearMap.congr_fun (hg hST) ((rescale g S).symm (completedChainVertexEquiv V R f S))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at this
    rw [← this, sub_self]
  rw [arrow_completedSignedWeightedHypercube_eq_zero_of_not_covBy hw hST, LinearMap.zero_apply,
    Pi.zero_apply, sub_zero]
  by_cases hsub : S ⊆ T
  · rcases eq_or_ne S T with rfl | hne
    · rw [h₀, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    · -- The chain vanishes at the vertices at distance at least two below `T`.
      have hcard : #S + 2 ≤ #T := by
        have h₃ := card_lt_card (hsub.ssubset_of_ne hne)
        have h₄ : #S + 1 ≠ #T := fun h ↦ hST (covBy_iff_card_sdiff_eq_one.2 ⟨hsub, by
          rw [card_sdiff_of_subset hsub]
          lia⟩)
        lia
      have hfS : completedChainVertexEquiv V R f S = 0 := funext fun z ↦ by
        rw [completedChainVertexEquiv_apply, Pi.zero_apply]
        refine hf _ ?_
        have := card_le_univ T
        simp only [card_compl] at hC ⊢
        lia
      rw [hfS, map_zero, map_zero, map_zero, Pi.zero_apply]
  · rw [H.arrow_eq_zero hsub, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-- **Comparison of a hypercube on the lattice with a weighted cube complex which contracts onto
cubes of dimension at most one.** Let `H` be a hypercube on the functions from the lattice to
`R[[U]]`, without vertex differentials, whose edge maps are the face maps of a face-monotone weight
`w` multiplied by units. Suppose that the completed oriented boundary for `w` contracts by a
homotopy which raises the dimension of the cubes by at most one, and that the inclusion of the
retract takes values in the chains on cubes of dimension at most one. Then the total complex of `H`
is homotopy equivalent to the completed oriented boundary. There is no condition on the arrows of
`H` of length at least two. -/
theorem HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction {N : Type*} [AddCommGroup N]
    [Module (PowerSeries R) N] {dN : Module.End (PowerSeries R) N} (hw : IsFaceMonotone w)
    (h : HasUnitFaceMaps w H a b) (h₀ : ∀ S, H.arrow S S = 0)
    (κ : LinearSpecialContraction (completedSignedWeightedBoundary R w) dN)
    (hκ : ∀ (q : ℕ) (f : PlumbingCube V → PowerSeries R), (∀ C, q ≤ #C.directions → f C = 0) →
      ∀ C, q + 1 ≤ #C.directions → κ.homotopy f C = 0)
    (hi : ∀ f C, 2 ≤ #C.directions → κ.incl f C = 0) :
    Nonempty (LinearHomotopyEquiv H.total (completedSignedWeightedBoundary R w)) := by
  obtain ⟨g, hg⟩ := h.exists_arrow_comp_rescale_eq hw h₀
    (hasUnitFaceMaps_completedSignedWeightedHypercube hw)
    fun S ↦ arrow_completedSignedWeightedHypercube_eq_zero_of_not_covBy hw fun h ↦ h.lt.ne rfl
  -- The chains on the cubes of dimension less than `q`.
  let F (q : ℕ) : Submodule (PowerSeries R) (PlumbingCube V → PowerSeries R) :=
    Submodule.pi {C | q ≤ #C.directions} fun _ ↦ ⊥
  have hF {q : ℕ} {f : PlumbingCube V → PowerSeries R} :
      f ∈ F q ↔ ∀ C, q ≤ #C.directions → f C = 0 := by simp [F, Submodule.mem_pi]
  let D' := (rescaledVertexEquiv g).symm.conj H.total
  have hsq : (completedSignedWeightedBoundary R w + (D' - completedSignedWeightedBoundary R w)) ∘ₗ
      (completedSignedWeightedBoundary R w + (D' - completedSignedWeightedBoundary R w)) =
        completedSignedWeightedBoundary R w ∘ₗ completedSignedWeightedBoundary R w := by
    rw [add_sub_cancel, completedSignedWeightedBoundary_comp_self hw, ← LinearEquiv.conj_comp,
      H.total_comp_total, map_zero]
  obtain ⟨E⟩ := κ.nonempty_linearHomotopyEquiv_add (F := F)
    (δ := D' - completedSignedWeightedBoundary R w)
    ((Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun C ↦ hF.1 hf C (Nat.zero_le _))
    (fun f ↦ ⟨Fintype.card V + 1, hF.2 fun C hC ↦ absurd (card_le_univ C.directions) (by lia)⟩)
    (fun q ↦ Submodule.map_le_iff_le_comap.2 fun f hf ↦ hF.2 (hκ q f (hF.1 hf)))
    (by rintro _ ⟨f, rfl⟩; exact hF.2 (hi f))
    (fun q ↦ Submodule.map_le_iff_le_comap.2 fun f hf ↦ hF.2 fun C hC ↦
      conj_total_sub_apply_eq_zero hw h₀ hg (hF.1 hf) hC) hsq
  rw [add_sub_cancel] at E
  refine ⟨LinearHomotopyEquiv.trans (.ofLinearEquiv (rescaledVertexEquiv g).symm ?_) E⟩
  exact LinearMap.ext fun _ ↦ by simp [D', LinearEquiv.conj_apply_apply]

end Rescaled

/-! ### Hypercubes that contract onto the lattice -/

section Transfer

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] {w : PlumbingCube V → ℤ}
  {C : Finset V → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module (PowerSeries R) (C S)]
  {H : ChainHypercube (PowerSeries R) C}
  {dN : Finset V → Module.End (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S)}
  {Cg : ∀ S, ZMod 2 → Submodule (PowerSeries R) (C S)}
  {Ng : Finset V → ZMod 2 → Submodule (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- If a hypercube contracts onto the lattice, a homotopy equivalence of the transferred hypercube
with the oriented hypercube of a weight gives one of the total complex with the completed oriented
complex of the cubes. -/
theorem nonempty_linearHomotopyEquiv_of_homotopyEquiv_transfer (hw : IsFaceMonotone w)
    (E : ChainHypercube.HomotopyEquiv (H.transfer c) (completedSignedWeightedHypercube R w hw)) :
    Nonempty (LinearHomotopyEquiv H.total (completedSignedWeightedBoundary R w)) := by
  refine ⟨(H.transferContraction c).toLinearContraction.toLinearHomotopyEquiv.symm.trans
    (E.total.trans (.ofLinearEquiv (completedChainVertexEquiv V R).symm ?_))⟩
  rw [total_completedSignedWeightedHypercube]
  exact LinearMap.ext fun _ ↦ by simp

/-- **Comparison of a hypercube which contracts onto the lattice with the complex of the cubes.**
Let `H` be a hypercube of chain complexes over `R[[U]]` on the subsets of `V`, graded modulo two,
whose vertex complexes contract by graded contractions onto the functions from the lattice `ℤ^V` to
`R[[U]]`, placed in even degree. Suppose that along the edges the transferred arrows are the face
maps for a face-monotone weight `w`, multiplied by units of `R[[U]]`, and that the transferred
arrows of odd length at least three vanish. Then the total complex of `H` is homotopy equivalent to
the completed oriented complex of the cubes with the weight `w`.

The transferred arrows of positive even length vanish by parity, and the units need not satisfy any
condition, so the only obstructions to this comparison are the transferred arrows of odd length at
least three. -/
theorem nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary (hw : IsFaceMonotone w)
    (hH : H.IsGraded Cg 1) (hi : ∀ S, (c S).incl.IsHomogeneous (Ng S) (Cg S) 0)
    (hp : ∀ S, (c S).proj.IsHomogeneous (Cg S) (Ng S) 0)
    (hh : ∀ S, (c S).homotopy.IsHomogeneous (Cg S) (Cg S) 1) (hN₀ : ∀ S, Ng S 0 = ⊤)
    (hN₁ : ∀ S, Ng S 1 = ⊥) (h : HasUnitFaceMaps w (H.transfer c) a b)
    (hodd : ∀ ⦃S T : Finset V⦄, S ⊆ T → Odd #(T \ S) → 3 ≤ #(T \ S) →
      (H.transfer c).arrow S T = 0) :
    Nonempty (LinearHomotopyEquiv H.total (completedSignedWeightedBoundary R w)) := by
  obtain ⟨-, E, -⟩ := h.exists_homotopyEquiv hw fun S T hST ↦
    (hH.transfer hi hp hh).arrow_eq_zero_of_not_covBy (hN₀ S) (hN₁ T) hST (@hodd S T)
  exact nonempty_linearHomotopyEquiv_of_homotopyEquiv_transfer hw E

/-- **The comparison for at most two vertices.** Let `H` be a hypercube of chain complexes over
`R[[U]]` on the subsets of a set `V` with at most two elements, graded modulo two, whose vertex
complexes contract by graded contractions onto the functions from the lattice `ℤ^V` to `R[[U]]`,
placed in even degree. If along the edges the transferred arrows are the face maps for a
face-monotone weight `w`, multiplied by arbitrary units of `R[[U]]`, then the total complex of `H`
is homotopy equivalent to the completed oriented complex of the cubes with the weight `w`. No
condition on the units or on the arrow of `H` along the diagonal of the square is needed: the former
can be rescaled to the signs of the oriented complex, and the transferred diagonal arrow vanishes by
parity. -/
theorem nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary_of_card_le_two
    (hw : IsFaceMonotone w) (hV : Fintype.card V ≤ 2) (hH : H.IsGraded Cg 1)
    (hi : ∀ S, (c S).incl.IsHomogeneous (Ng S) (Cg S) 0)
    (hp : ∀ S, (c S).proj.IsHomogeneous (Cg S) (Ng S) 0)
    (hh : ∀ S, (c S).homotopy.IsHomogeneous (Cg S) (Cg S) 1) (hN₀ : ∀ S, Ng S 0 = ⊤)
    (hN₁ : ∀ S, Ng S 1 = ⊥) (h : HasUnitFaceMaps w (H.transfer c) a b) :
    Nonempty (LinearHomotopyEquiv H.total (completedSignedWeightedBoundary R w)) := by
  refine nonempty_linearHomotopyEquiv_completedSignedWeightedBoundary hw hH hi hp hh hN₀ hN₁ h
    fun S T _ _ h₃ ↦ ?_
  -- There is no arrow of length at least three.
  have := card_le_univ (T \ S)
  omega

end Transfer

end PlumbingCube

end TauCeti
