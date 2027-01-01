/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Locus
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Bounded chains of Witt vector lattices

Let `k` be a commutative ring, `p` a prime, and `μ₀, …, μ_{d-1} : Fin n → ℤ`. The *bounded chains*
over a perfect `k`-algebra `S` of characteristic `p` are the chains `Λ₀, Λ₁, …, Λ_d` of
`W(S)`-lattices in `W(S)[1/p]ⁿ` such that the relative position of `Λ_i` and `Λ_{i+1}` is at most
`μ_i` at every perfect field point of `S`. They form a closed subfunctor of the product of `d + 1`
copies of the Witt vector affine Grassmannian.

For `n = 2`, we also consider the chains of *minuscule* steps, where `μ_i = (1, 0)` and `Λ₀` is the
standard lattice. Since `(1, 0)` is minimal, the steps are then in relative position `(1, 0)`. The
*zero fibre* of the minuscule convolution map, which sends a chain of `d = 2 m` steps to `Λ_d`, is
the closed locus where `Λ_d = p ^ m Λ₀`.

## Main definitions

* `TauCeti.AffineGrassmannian.wittBoundedChains`: the functor of bounded chains of lattices.
* `TauCeti.AffineGrassmannian.wittMinusculeChains`: the chains of minuscule steps in rank two which
  begin with the standard lattice.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber`: the zero fibre of the minuscule convolution
  map in rank two.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittBoundedChains_iff_hasRelativePositionLE`: over a perfect
  field, the bounds are bounds on the relative positions of lattices over a discrete valuation ring.
* `TauCeti.AffineGrassmannian.wittBoundedChains_mono`: larger bounds allow more chains.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittBoundedChains_iff`: the bounded chains are
  closed in the product of affine Grassmannians.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittBoundedChains_ι`: whether a tuple of lattices
  over a perfect field is a bounded chain can be tested over an extension field.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittMinusculeChains_iff` and
  `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittMinusculeZeroFiber_iff`: the chains of
  minuscule steps and the zero fibre are closed.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n d : ℕ}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

variable (k) in
/-- The functor of *bounded chains* of lattices: chains `Λ₀, …, Λ_d` such that `Λ_i` and `Λ_{i+1}`
are in relative position at most `μ i` at every perfect field point. -/
noncomputable def wittBoundedChains (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittRelativePositionLELocus μ (fun i ↦ FunctorToTypes.pi.π _ i.castSucc)
    fun i ↦ FunctorToTypes.pi.π _ i.succ

variable {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.AffineGrassmannian.wittBoundedChains`. -/
@[simp↓]
theorem mem_wittBoundedChains : Λ ∈ (wittBoundedChains k μ).obj S ↔
    ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ) :=
  mem_wittRelativePositionLELocus

/-- Over a perfect field `K`, the bounds on the steps of a chain are bounds on the relative
positions of lattices over the discrete valuation ring `W(K)`. -/
theorem mem_wittBoundedChains_iff_hasRelativePositionLE {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p K) (Localization.Away (p : WittVector p K))
      (Fin n → Localization.Away (p : WittVector p K))} :
    Λ ∈ (wittBoundedChains k μ).obj ⟨.of k K, hK⟩ ↔ ∀ i : Fin d,
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : WittVector p K)) (μ i)
        (Λ i.castSucc) (Λ i.succ) := by
  obtain ⟨_, hK₀⟩ := CommAlgCat.isPerfectFpAlgebra_iff.1 hK
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hK₀
  exact mem_wittBoundedChains.trans <| forall_congr' fun _ ↦
    hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)

/-- Larger bounds on the steps allow more chains. -/
theorem wittBoundedChains_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBoundedChains.{w} (p := p) k μ ≤ wittBoundedChains k μ' :=
  wittRelativePositionLELocus_mono h

/-- The bounded chains are closed in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittBoundedChains_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈ (wittBoundedChains k μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_wittRelativePositionLELocus_iff μ _ _ Λ

/-- Whether a tuple of lattices over a perfect field is a bounded chain can be tested over a perfect
extension field. -/
theorem isFieldwiseEmbedding_wittBoundedChains_ι (μ : Fin d → Fin n → ℤ) :
    IsFieldwiseEmbedding (wittBoundedChains.{w} (p := p) k μ).ι :=
  isFieldwiseEmbedding_wittRelativePositionLELocus_ι μ _ _

/-! ### Minuscule steps in rank two -/

section Minuscule

open Matrix TauCeti.CommAlgCat

local notation "𝕎" => WittVector p

variable (p k d) in
/-- **The chains of `d` minuscule steps** in the Witt vector affine Grassmannian of `GL₂`: the
chains `Λ₀, …, Λ_d` of lattices such that `Λ₀` is the standard lattice, and `Λ_i` and `Λ_{i+1}` are
in relative position `(1, 0)` at every perfect field point. They are the points of the `d`-step
minuscule convolution Grassmannian. The position `(1, 0)` is minimal, so that it is enough to bound
the steps by it. -/
noncomputable def wittMinusculeChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  { obj S := {Λ | Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2)}
    map {S T} f Λ hΛ := by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, FunctorToTypes.pi_map_apply, hΛ,
        perfectAlgebraWittLatticeFunctor_map_apply]
      exact awayNatCastBaseChange_standard _ } ⊓
    wittBoundedChains k fun _ : Fin d ↦ Pi.single 0 1

variable (p k n) in
/-- **The zero fibre of the minuscule convolution map** of `2 n` steps, for the Witt vector affine
Grassmannian of `GL₂`: the chains `Λ₀, …, Λ_{2n}` of minuscule steps, beginning with the standard
lattice, such that `Λ₀` and `Λ_{2n}` are in relative position `(n, n)`. By
`TauCeti.AffineGrassmannian.mem_wittMinusculeZeroFiber` the last condition is the equation
`Λ_{2n} = p ^ n Λ₀`. In the affine Grassmannian of `PGL₂`, it says that `Λ_{2n}` is the base
point. -/
noncomputable def wittMinusculeZeroFiber : Subfunctor (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittMinusculeChains p k (2 * n) ⊓ wittRelativePositionLELocus (fun (_ : Unit) _ ↦ (n : ℤ))
    (fun _ ↦ FunctorToTypes.pi.π _ 0) fun _ ↦ FunctorToTypes.pi.π _ (Fin.last _)

variable {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p S.obj)
  (Localization.Away (p : WittVector p S.obj)) (Fin 2 → Localization.Away (p : WittVector p S.obj))}

/-- The chains of minuscule steps are those with steps of type `(1, 0)` which begin with the
standard lattice. -/
@[simp↓]
theorem mem_wittMinusculeChains : Λ ∈ (wittMinusculeChains p k d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      ∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ) :=
  -- By definition, membership in the intersection of two subfunctors is the conjunction.
  and_congr_right fun _ ↦ mem_wittBoundedChains.trans <| forall_congr' fun _ ↦
    hasWittRelativePositionLE_iff_of_forall_eq_or_eq (m := 0) (by simp [Fin.forall_fin_two])

/-- The zero fibre consists of the chains with steps of type `(1, 0)` from the standard lattice
`Λ₀` to `p ^ n Λ₀`. -/
@[simp↓]
theorem mem_wittMinusculeZeroFiber {Λ : Fin (2 * n + 1) → ProjectiveLattice (𝕎 S.obj)
    (Localization.Away (p : 𝕎 S.obj)) (Fin 2 → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (wittMinusculeZeroFiber p k n).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        (∀ i : Fin (2 * n), HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
        Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^ (n : ℤ)) • Λ 0 := by
  have := S.property.perfectRing
  exact (and_congr mem_wittMinusculeChains (mem_wittRelativePositionLELocus.trans
    ((forall_const Unit).trans
      (hasWittRelativePositionLE_const_iff S.property.natCast_eq_zero _)))).trans and_assoc

/-- The zero fibre consists of chains of minuscule steps. -/
theorem wittMinusculeZeroFiber_le_wittMinusculeChains :
    wittMinusculeZeroFiber.{w} p k n ≤ wittMinusculeChains p k (2 * n) :=
  inf_le_left

/-- **The chains of minuscule steps are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeChains_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈
          (wittMinusculeChains p k d).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff
    (exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_standard_iff (Λ 0))
    (exists_ideal_map_mem_wittBoundedChains_iff _ Λ)

/-- **The zero fibre of the minuscule convolution map is closed** in the product of affine
Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeZeroFiber_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
          perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈ (wittMinusculeZeroFiber p k n).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff (exists_ideal_map_mem_wittMinusculeChains_iff Λ)
    (exists_ideal_map_mem_wittRelativePositionLELocus_iff _ _ _ Λ)

end Minuscule

end TauCeti.AffineGrassmannian
