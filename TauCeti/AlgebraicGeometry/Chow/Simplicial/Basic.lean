/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Simplex
public import TauCeti.AlgebraicGeometry.Chow.Cubical.Basic
import Mathlib.Data.Fin.Pigeonhole
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.Order.Fin.Induction

/-!
# Face-admissible cycles on algebraic simplices

Let `X` be a scheme. The group `z_j(X, n)` of Bloch's cycle complex, in dimension grading `j`, is
the subgroup `Chow.simplicialCycles X j n` of the algebraic cycles on the algebraic `n`-simplex over
`X` all of whose components have dimension `j + n` and meet every face of dimension `m` in dimension
at most `j + m`. On an equidimensional scheme of dimension `d`, codimension `p` corresponds to
`j = d - p`.

The faces of the simplex are the images of the closed immersions
`AlgebraicGeometry.AffineSpace.simplexMap X φ` for the order embeddings `φ` of vertices, and
dimensions are tested on points: the dimension of the closure of a point is its height in the
specialization order. The main result is that, over a locally Noetherian scheme `X`, the inverse
image of an admissible support under the map of simplices induced by any order-preserving map of
vertices is admissible in the same dimension grading (`Chow.IsAdmissibleSimplexSupport.preimage`).
This applies to the faces and to the degeneracies.

For quasi-compact `X` the group `z_j(X, n)` is free on the points whose closures are such components
(`Chow.simplicialCyclesEquivFinsupp`).

In degree zero, `z_j(X, 0)` is the group of `j`-dimensional cycles on `X`
(`Chow.simplicialCyclesZeroEquiv`). In degree one, `z_j(X, 1)` is the group of cubical cycles on the
affine line over `X` (`Chow.simplicialCycles_one`). If `X` is locally Noetherian of dimension at
most `d`, all cycles of dimension `d + n` are admissible
(`Chow.simplicialCycles_eq_cyclesOfDimension_of_dim_le`).

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Definition 17.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {m n : ℕ}

/-- A subset of the algebraic `n`-simplex over `X` is admissible in dimension grading `j` if its
intersection with every face of dimension `m`, including the simplex itself, has dimension at most
`j + m`. If `j + m` is negative, the intersection must be empty. -/
def IsAdmissibleSimplexSupport (X : Scheme.{u}) (j : ℤ) (n : ℕ)
    (Z : Set 𝔸(ULift.{u} (Fin n); X)) : Prop :=
  ∀ ⦃m : ℕ⦄ (φ : Fin (m + 1) ↪o Fin (n + 1)), ∀ y ∈ simplexMap X φ ⁻¹' Z,
    ∃ b : ℕ, height y ≤ b ∧ (b : ℤ) ≤ j + m

/-- Admissibility is the dimension bound on every iterated face. -/
lemma isAdmissibleSimplexSupport_iff {Z : Set 𝔸(ULift.{u} (Fin n); X)} :
    IsAdmissibleSimplexSupport X j n Z ↔
      ∀ ⦃m : ℕ⦄ (φ : Fin (m + 1) ↪o Fin (n + 1)), ∀ y ∈ simplexMap X φ ⁻¹' Z,
        ∃ b : ℕ, height y ≤ b ∧ (b : ℤ) ≤ j + m :=
  Iff.rfl

namespace IsAdmissibleSimplexSupport

/-- A subset of an admissible support is admissible. -/
lemma mono {Z W : Set 𝔸(ULift.{u} (Fin n); X)} (hW : IsAdmissibleSimplexSupport X j n W)
    (h : Z ⊆ W) : IsAdmissibleSimplexSupport X j n Z :=
  fun _ φ y hy ↦ hW φ y (h hy)

/-- Over a locally Noetherian scheme, the dimension bound for the inverse image of an admissible
support under the map of simplices induced by any order-preserving map of vertices. -/
lemma exists_height_le [IsLocallyNoetherian X] {Z : Set 𝔸(ULift.{u} (Fin n); X)}
    (hZ : IsAdmissibleSimplexSupport X j n Z) (φ : Fin (m + 1) →o Fin (n + 1))
    {y : 𝔸(ULift.{u} (Fin m); X)} (hy : y ∈ simplexMap X φ ⁻¹' Z) :
    ∃ b : ℕ, height y ≤ b ∧ (b : ℤ) ≤ j + m := by
  induction φ using Fin.orderHom_induction with
  | orderEmbedding φ => exact hZ φ y hy
  | comp_predAbove i θ ih =>
    -- The fibres of the codegeneracy have dimension one.
    rw [OrderHom.comp_coe, funext (Fin.predAboveOrderHom_coe i), ← simplexMap_comp,
      simplexMap_predAbove, Set.mem_preimage, Scheme.Hom.comp_apply] at hy
    obtain ⟨b, hb, hbj⟩ := ih hy
    refine ⟨b + 1, ?_, by push_cast; omega⟩
    exact (height_le_height_add_of_relativeDimensionLE (cubeForget X i) 1 y).trans (by
      push_cast; gcongr)

/-- Over a locally Noetherian scheme, the inverse image of an admissible support under the map of
simplices induced by an order-preserving map of vertices is admissible, in the same dimension
grading. -/
lemma preimage [IsLocallyNoetherian X] {Z : Set 𝔸(ULift.{u} (Fin n); X)}
    (hZ : IsAdmissibleSimplexSupport X j n Z) (φ : Fin (m + 1) →o Fin (n + 1)) :
    IsAdmissibleSimplexSupport X j m (simplexMap X φ ⁻¹' Z) := fun l ψ y hy ↦ by
  refine hZ.exists_height_le (φ.comp ψ.toOrderHom) ?_
  rwa [Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply, simplexMap_comp] at hy

end IsAdmissibleSimplexSupport

/-- The empty subset is admissible in every dimension grading. -/
@[simp]
lemma isAdmissibleSimplexSupport_empty (X : Scheme.{u}) (j : ℤ) (n : ℕ) :
    IsAdmissibleSimplexSupport X j n ∅ :=
  fun _ _ _ hy ↦ hy.elim

/-- A union is admissible exactly when both subsets are. -/
@[simp]
lemma isAdmissibleSimplexSupport_union {Z W : Set 𝔸(ULift.{u} (Fin n); X)} :
    IsAdmissibleSimplexSupport X j n (Z ∪ W) ↔
      IsAdmissibleSimplexSupport X j n Z ∧ IsAdmissibleSimplexSupport X j n W :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun h _ φ y hy ↦ hy.elim (h.1 φ y) (h.2 φ y)⟩

/-- The points of the algebraic `n`-simplex over `X` whose closures are the integral generators of
`z_j(X, n)`: the closures have dimension `j + n` and are admissible. -/
def admissibleSimplexPoints (X : Scheme.{u}) (j : ℤ) (n : ℕ) : Set 𝔸(ULift.{u} (Fin n); X) :=
  pointsOfDimension _ (j + n) ∩ {x | IsAdmissibleSimplexSupport X j n (closure {x})}

/-- Membership requires the prescribed dimension and admissibility of the closure. -/
lemma mem_admissibleSimplexPoints_iff {x : 𝔸(ULift.{u} (Fin n); X)} :
    x ∈ admissibleSimplexPoints X j n ↔
      x ∈ pointsOfDimension _ (j + n) ∧ IsAdmissibleSimplexSupport X j n (closure {x}) :=
  Iff.rfl

/-- The group `z_j(X, n)` of **face-admissible cycles on the algebraic `n`-simplex** over `X`, in
dimension grading `j`, as a subgroup of the algebraic cycles: their components have dimension
`j + n` and meet every face in the expected dimension. -/
def simplicialCycles (X : Scheme.{u}) (j : ℤ) (n : ℕ) :
    AddSubgroup (AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ) :=
  Function.locallyFinsuppWithin.supported ℤ Set.univ (admissibleSimplexPoints X j n)

/-- A cycle is face-admissible exactly when it is supported at admissible points. -/
@[simp]
lemma mem_simplicialCycles_iff {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ} :
    α ∈ simplicialCycles X j n ↔ α.support ⊆ admissibleSimplexPoints X j n :=
  Iff.rfl

/-- A simplicial cycle is an ordinary cycle of dimension `j + n` on the simplex. -/
lemma simplicialCycles_le_cyclesOfDimension :
    simplicialCycles X j n ≤ cyclesOfDimension _ (j + n) :=
  fun _ h ↦ mem_cyclesOfDimension_iff.mpr fun _ hx ↦ (mem_simplicialCycles_iff.mp h hx).1

/-- The cycle with a single coefficient is face-admissible exactly when its coefficient vanishes or
its generic point is admissible. -/
lemma single_mem_simplicialCycles_iff [DecidableEq 𝔸(ULift.{u} (Fin n); X)]
    {x : 𝔸(ULift.{u} (Fin n); X)} {r : ℤ} :
    Function.locallyFinsuppWithin.single x r ∈ simplicialCycles X j n ↔
      r = 0 ∨ x ∈ admissibleSimplexPoints X j n :=
  Function.locallyFinsuppWithin.single_mem_supported_iff

/-- Two simplicial cycles agree if their coefficients agree at the admissible points. -/
@[ext]
lemma simplicialCycles_ext {α β : simplicialCycles X j n}
    (h : ∀ x : admissibleSimplexPoints X j n, α.val x.val = β.val x.val) : α = β :=
  Function.locallyFinsuppWithin.supported_ext fun x hx ↦ h ⟨x, hx⟩

/-- Over a quasi-compact base, the group `z_j(X, n)` is the free abelian group on the admissible
points: a cycle corresponds to its coefficients. -/
def simplicialCyclesEquivFinsupp (X : Scheme.{u}) [CompactSpace X] (j : ℤ) (n : ℕ) :
    simplicialCycles X j n ≃ₗ[ℤ] (admissibleSimplexPoints X j n →₀ ℤ) :=
  have : CompactSpace 𝔸(ULift.{u} (Fin n); X) :=
    QuasiCompact.compactSpace_of_compactSpace (𝔸(ULift.{u} (Fin n); X) ↘ X)
  (Function.locallyFinsuppWithin.supportedEquivFinsupp ℤ
    (admissibleSimplexPoints X j n)).toIntLinearEquiv

/-- The coordinates of a simplicial cycle are its coefficients at the admissible points. -/
@[simp]
lemma simplicialCyclesEquivFinsupp_apply [CompactSpace X] (α : simplicialCycles X j n)
    (x : admissibleSimplexPoints X j n) :
    simplicialCyclesEquivFinsupp X j n α x = α.val x.val :=
  have : CompactSpace 𝔸(ULift.{u} (Fin n); X) :=
    QuasiCompact.compactSpace_of_compactSpace (𝔸(ULift.{u} (Fin n); X) ↘ X)
  Function.locallyFinsuppWithin.supportedEquivFinsupp_apply α x

/-- The simplicial cycle with given coordinates has them as its coefficients. -/
@[simp]
lemma simplicialCyclesEquivFinsupp_symm_apply [CompactSpace X]
    (v : admissibleSimplexPoints X j n →₀ ℤ) (x : admissibleSimplexPoints X j n) :
    ((simplicialCyclesEquivFinsupp X j n).symm v).val x.val = v x := by
  rw [← simplicialCyclesEquivFinsupp_apply, LinearEquiv.apply_symm_apply]

/-- In degree zero there is no condition on faces. -/
@[simp]
lemma simplicialCycles_zero (X : Scheme.{u}) (j : ℤ) :
    simplicialCycles X j 0 = cyclesOfDimension _ j := by
  refine le_antisymm (by simpa using simplicialCycles_le_cyclesOfDimension (X := X) (n := 0))
    fun α hα ↦ mem_simplicialCycles_iff.mpr fun x hx ↦ ?_
  have hx := mem_cyclesOfDimension_iff.mp hα hx
  refine mem_admissibleSimplexPoints_iff.mpr ⟨by simpa using hx, fun m φ y hy ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := mem_pointsOfDimension.mp hx
  have := isClosedImmersion_simplexMap (S := X) φ.injective
  refine ⟨b, ?_, by omega⟩
  rw [← hb, ← (simplexMap X φ).height_apply_eq_height]
  exact height_mono (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy))

/-- The `1`-simplex over `X` is the `1`-cube over `X`, with the same faces, so the two notions of
admissible support agree on it. -/
lemma isAdmissibleSimplexSupport_one_iff {Z : Set 𝔸(ULift.{u} (Fin 1); X)} :
    IsAdmissibleSimplexSupport X j 1 Z ↔ IsAdmissibleCubeSupport X j 1 Z := by
  -- The two vertices of the `1`-simplex are the two faces of the `1`-cube.
  have hv (ε : Bool) : simplexMap X (if ε then 0 else Fin.last 1).succAbove =
      cubeFace X (0 : Fin 1) (if ε then 1 else 0) := by
    cases ε
    · simpa using simplexMap_succAbove_last (S := X) (n := 0)
    · simpa using simplexMap_succAbove_zero (S := X) (n := 0)
  simp only [isAdmissibleCubeSupport_succ_iff, isAdmissibleCubeSupport_zero_iff]
  refine ⟨fun h ↦ ⟨fun y hy ↦ h (RelEmbedding.refl _) y (by simpa using hy), fun i ε y hy ↦ ?_⟩,
    fun ⟨h, hf⟩ m φ y hy ↦ ?_⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    simpa using h (Fin.succAboveOrderEmb (if ε then 0 else Fin.last 1)) y
      (by rwa [Fin.coe_succAboveOrderEmb, hv])
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have := Fin.le_of_embedding φ.toEmbedding
      omega
    · obtain ⟨ε, hε⟩ : ∃ ε : Bool, ⇑φ = (if ε then 0 else Fin.last 1 : Fin 2).succAbove := by
        obtain h0 | h0 : φ 0 = 0 ∨ φ 0 = 1 := by grind
        · exact ⟨false, funext fun i ↦ by obtain rfl := Fin.fin_one_eq_zero i; simpa using h0⟩
        · exact ⟨true, funext fun i ↦ by obtain rfl := Fin.fin_one_eq_zero i; simpa using h0⟩
      simpa using hf 0 ε y (by rwa [← hv, ← hε])
    · have hφ : ⇑φ = id := φ.strictMono.eq_id
      exact h y (by simpa [hφ] using hy)

/-- The simplicial cycles on the `1`-simplex over `X` are the cubical cycles on the `1`-cube
over `X`. -/
lemma simplicialCycles_one (X : Scheme.{u}) (j : ℤ) :
    simplicialCycles X j 1 = cubicalCycles X j 1 := by
  ext α
  simp only [mem_simplicialCycles_iff, mem_cubicalCycles_iff, Set.subset_def,
    mem_admissibleSimplexPoints_iff, mem_admissibleCubePoints_iff,
    isAdmissibleSimplexSupport_one_iff]

/-- If the required ambient dimension is negative there are no simplicial cycles. -/
lemma simplicialCycles_eq_bot_of_neg (h : j + n < 0) : simplicialCycles X j n = ⊥ :=
  le_bot_iff.mp (simplicialCycles_le_cyclesOfDimension.trans_eq
    (cyclesOfDimension_eq_bot_of_neg _ h))

/-- If the base is locally Noetherian of dimension at most `d`, every cycle of dimension `d + n` on
the `n`-simplex is face-admissible. -/
lemma simplicialCycles_eq_cyclesOfDimension_of_dim_le [IsLocallyNoetherian X] {d : ℕ}
    (hX : topologicalKrullDim X ≤ d) (n : ℕ) :
    simplicialCycles X d n = cyclesOfDimension _ ((d : ℤ) + n) := by
  refine le_antisymm simplicialCycles_le_cyclesOfDimension fun α hα ↦
    mem_simplicialCycles_iff.mpr fun x hx ↦ mem_admissibleSimplexPoints_iff.mpr
      ⟨mem_cyclesOfDimension_iff.mp hα hx, fun m _ y _ ↦ ?_⟩
  exact (isAdmissibleCubeSupport_univ_of_dim_le hX m).exists_height_le (Set.mem_univ y)

/-- In degree zero the group `z_j(X, 0)` is the group of `j`-dimensional cycles on `X`. -/
def simplicialCyclesZeroEquiv (X : Scheme.{u}) (j : ℤ) :
    simplicialCycles X j 0 ≃+ cyclesOfDimension X j :=
  (AddEquiv.addSubgroupCongr
    ((simplicialCycles_zero X j).trans (cubicalCycles_zero X j).symm)).trans
      (cubicalCyclesZeroEquiv X j)

/-- The identification in degree zero transports each coefficient to its image on the base. -/
@[simp]
lemma simplicialCyclesZeroEquiv_apply (α : simplicialCycles X j 0)
    (y : 𝔸(ULift.{u} (Fin 0); X)) :
    (simplicialCyclesZeroEquiv X j α : AlgebraicCycle X ℤ) ((𝔸(ULift.{u} (Fin 0); X) ↘ X) y) =
      (α : AlgebraicCycle _ ℤ) y := by
  rw [simplicialCyclesZeroEquiv, AddEquiv.trans_apply, cubicalCyclesZeroEquiv_apply,
    AddEquiv.addSubgroupCongr_apply]

/-- The `0`-simplex over `X` is the `0`-cube over `X`, and the identifications of the simplicial and
of the cubical cycles on it with the cycles on `X` agree. -/
lemma simplicialCyclesZeroEquiv_eq_cubicalCyclesZeroEquiv (α : simplicialCycles X j 0) :
    simplicialCyclesZeroEquiv X j α =
      cubicalCyclesZeroEquiv X j ⟨α.val, by simpa using α.property⟩ :=
  (rfl)

end TauCeti.AlgebraicGeometry.Chow
