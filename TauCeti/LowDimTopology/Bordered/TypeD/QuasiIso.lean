/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.InducedModule
public import TauCeti.LowDimTopology.Bordered.TypeA.Homology

/-!
# Quasi-isomorphisms of bounded type `D` structures are homotopy equivalences

Let `(A, d)` be a differential algebra over a ring `R` of characteristic two, with idempotent
cycles `ι s`, and let `N` be a type `D` structure over `A` whose coefficients strictly increase a
height `h : X → ℕ` on its generators: `coeff x y ≠ 0` only when `h x < h y`. Then the induced
differential module `A ⊠ N` (`TauCeti.TypeDStructure.inducedModule`) is semifree: the height
filters it by sub-modules spanned by generators, and the induced differential acts on the graded
pieces through `d` alone. This file proves the two classical consequences of semifreeness, in the
language of type `D` structures.

* **Acyclic means contractible.** If `A ⊠ N` is acyclic, then the identity morphism of `N` is a
  boundary: there is a morphism `K` from `N` to itself with `∂K = id`
  (`TauCeti.TypeDStructure.exists_mem_morphisms_morphismDifferential_eq_idMorphism`). The rows of
  `K` are constructed by downward induction on the height. The row of `∂K = d K + K * δ + δ * K`
  at `x` is the box differential of the row `K x` plus `∑ z, δ x z * K z`, and only rows `K z` with
  `h z > h x` enter the second term. Once those rows satisfy `∂K = id`, the row vector
  `r = id x + ∑ z, δ x z * K z` is a cycle of `A ⊠ N`, by the structure equation
  `d δ + δ * δ = 0`; a primitive of `r`, multiplied on the left by `ι (idem x)`, is the row `K x`.
  Conversely, `φ ↦ φ ⬝ K` contracts `A ⊠ N` when `∂K = id`, so `A ⊠ N` is acyclic exactly when
  `N` is contractible (`TauCeti.TypeDStructure.ker_le_range_inducedDifferential_iff`).
* **Quasi-isomorphisms are homotopy equivalences.** Let `F` be a homomorphism from `N` to a second
  such type `D` structure `N'`. The mapping cone of `F` (`TauCeti.TypeDStructure.cone`) carries a
  height of the same kind, and its induced module is the mapping cone of the chain map
  `φ ↦ φ ⬝ F` from `A ⊠ N` to `A ⊠ N'`. If that chain map is a quasi-isomorphism, the induced
  module of the cone is acyclic, so the cone is contractible. The blocks of a contraction `K` of
  the cone give a homotopy inverse `G = K₂₁` of `F` together with the homotopies `K₁₁` and `K₂₂`:
  `∂K₁₁ = F * G + id` and `∂K₂₂ = G * F + id`
  (`TauCeti.TypeDStructure.exists_homotopy_inverse_of_morphismDifferential_cone_eq_idMorphism`).
  Hence `φ ↦ φ ⬝ F` is a quasi-isomorphism exactly when `F` is a homotopy equivalence
  (`TauCeti.TypeDStructure.bijective_homologyMap_inducedHom_iff`).
* **The box tensor product.** Combined with the homotopy invariance of the box tensor product over
  the idempotents with a strictly unital, bounded type `A` module `M`
  (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`), this gives its invariance under
  quasi-isomorphisms of the type `D` structure: if `φ ↦ φ ⬝ F` is a quasi-isomorphism of the
  induced modules, then `F` induces a bijection from the homology of `M ⊠ N` onto that of `M ⊠ N'`
  (`TauCeti.TypeDStructure.bijective_homologyMap_typeABoxTensorMap`). The invariance in the
  module variable is `TauCeti.TypeDStructure.homologyMap_boxTensorMap_bijective`.

The height hypothesis cannot simply be dropped. Over `A = 𝔽₂[u]/(u²)` with `d = 0` and the single
idempotent `1`, the type `D` structure with one generator `x` and `δ x = u ⊗ x` induces the
acyclic module `A` with differential `a ↦ a u`, but every morphism `K = k` has
`∂K = k u + u k = 0 ≠ 1`.

The same lifting argument for free modules over an integer-graded differential graded algebra,
built from row-finite twisting cocycles, is `TauCeti.RowFiniteTwistingCocycle.exists_nullHomotopy`.
It does not apply here: type `D` structures are ungraded, and their induced modules are direct sums
of the projective summands `A * ι s` rather than free modules.

## Main results

* `TauCeti.TypeDStructure.exists_mem_morphisms_morphismDifferential_eq_idMorphism`: a bounded type
  `D` structure with acyclic induced module is contractible.
* `TauCeti.TypeDStructure.ker_le_range_inducedDifferential_iff`: for a bounded type `D` structure,
  the induced module is acyclic exactly when the structure is contractible.
* `TauCeti.TypeDStructure.exists_homotopy_inverse_of_morphismDifferential_cone_eq_idMorphism`: a
  homomorphism with contractible mapping cone is a homotopy equivalence.
* `TauCeti.TypeDStructure.bijective_homologyMap_inducedHom_iff`: a homomorphism of bounded type `D`
  structures induces a quasi-isomorphism of induced modules exactly when it is a homotopy
  equivalence.
* `TauCeti.TypeDStructure.bijective_homologyMap_typeABoxTensorMap`: the box tensor product with a
  strictly unital, bounded type `A` module preserves quasi-isomorphisms of bounded type `D`
  structures.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (type `D` structures and their induced modules, boundedness, and the box tensor
  product as a model of the derived tensor product).
* Y. Félix, S. Halperin and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics **205**, Springer, 2001, §6 (semifree modules over a differential graded algebra,
  whose quasi-isomorphisms are homotopy equivalences).
-/

public section

open MulOpposite LinearMap

namespace TauCeti

namespace TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' : Type*} [Fintype X] [Fintype X'] {N : TypeDStructure d ι X}
  {N' : TypeDStructure d ι X'}

/-! ### Rows of the morphism differential -/

omit [Fintype X'] in
/-- The box differential of `A ⊠ N` on the row of a matrix `G` at `x` is the row at `x` of
`d G + G * δ`. -/
private theorem boxDifferential_row (G : Matrix X' X A) (x : X') :
    N.boxDifferential d (G x) = (G.map d + G * N.coeff) x := by
  funext y
  simp [boxDifferential_apply, continuationMap_apply (R := R) (M := A) N.coeff, Matrix.mul_apply]

/-- The row of the morphism differential `∂K = d K + K * δ' + δ * K` at `x` is the box
differential of the row `K x` plus the row of `δ * K` at `x`. -/
private theorem morphismDifferential_row (K : Matrix X X' A) (x : X) :
    morphismDifferential N N' K x = N'.boxDifferential d (K x) + (N.coeff * K) x := by
  rw [boxDifferential_row, morphismDifferential_apply]
  rfl

/-! ### Acyclic bounded type `D` structures are contractible -/

section Contraction

variable [CharP R 2] [DecidableEq X] {h : X → ℕ}

omit [CharP R 2] [DecidableEq X] in
/-- The row at `x` of `δ * K` only depends on the rows of `K` above `x`: it agrees with the row at
`x` of `δ * K'` when `K` and `K'` agree on the rows of height `> h x`. -/
private theorem coeff_mul_row_eq (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {K K' : Matrix X X A}
    {x : X} (hKK' : ∀ z, h x < h z → K z = K' z) : (N.coeff * K) x = (N.coeff * K') x := by
  funext y
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : N.coeff x z = 0
  · simp [hz]
  · rw [hKK' z (hh x z hz)]

/-- For every matrix `K`, the matrix `r = id + δ * K` satisfies `d r + r * δ = δ * ∂K + δ`, by the
structure equation `d δ + δ * δ = 0`. So the rows of `r` are cycles of `A ⊠ N` wherever the
corresponding rows of `δ * ∂K` and `δ * id = δ` agree. -/
private theorem map_add_mul_coeff_idMorphism_add_coeff_mul (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (K : Matrix X X A) :
    (N.idMorphism + N.coeff * K).map d + (N.idMorphism + N.coeff * K) * N.coeff =
      N.coeff * morphismDifferential N N K + N.coeff := by
  have h2 := add_self_eq_zero_of_charTwo (M := Matrix X X A) R (N.coeff * (N.coeff * K))
  have hs : N.coeff.map d * K + N.coeff * (N.coeff * K) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.add_mul, N.map_coeff_add_coeff_mul_coeff, Matrix.zero_mul]
  have key : (N.idMorphism + N.coeff * K).map d + (N.idMorphism + N.coeff * K) * N.coeff +
        (N.coeff * (N.coeff * K) + N.coeff * (N.coeff * K)) =
      (N.coeff.map d * K + N.coeff * (N.coeff * K)) +
        (N.coeff * morphismDifferential N N K + N.coeff) := by
    rw [Matrix.map_add _ (map_add d), map_idMorphism N hι, hd.map_mul_matrix, Matrix.add_mul,
      idMorphism_mul (coeff_mem_morphisms N), morphismDifferential_apply, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  rwa [h2, add_zero, hs, zero_add] at key

/-- **The inductive step of the contraction.** Suppose the induced module is acyclic, in the form
of row vectors, and the coefficients increase the height `h`. If the differential of a morphism `K`
agrees with the identity morphism on the rows of height `> n`, then some morphism `K'` has
differential agreeing with the identity morphism on the rows of height `≥ n`. The rows of `K'` of
height `n` are primitives, multiplied on the left by their idempotents, of the cycles
`id x + ∑ z, δ x z * K z` of `A ⊠ N`, and its other rows are those of `K`. -/
private theorem exists_morphismDifferential_row_eq_of_succ (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hex : ∀ φ ∈ N.boxTensor A, N.boxDifferential d φ = 0 →
      ∃ ψ ∈ N.boxTensor A, N.boxDifferential d ψ = φ) {n : ℕ} {K : Matrix X X A}
    (hK : K ∈ morphisms N N)
    (hKrow : ∀ x, n + 1 ≤ h x → morphismDifferential N N K x = N.idMorphism x) :
    ∃ K' ∈ morphisms N N, ∀ x, n ≤ h x → morphismDifferential N N K' x = N.idMorphism x := by
  -- The rows of `r = id + δ * K` at height `n` are cycles of `A ⊠ N`.
  set r := N.idMorphism + N.coeff * K with hr_def
  have hr : r ∈ morphisms N N :=
    add_mem (N.idMorphism_mem_morphisms hidem) (mul_mem_morphisms (coeff_mem_morphisms N) hK)
  have hcyc : ∀ x, h x = n → r x ∈ N.boxTensor A ∧ N.boxDifferential d (r x) = 0 := by
    intro x hx
    refine ⟨mem_boxTensor_iff.mpr fun y => by
      rw [op_smul_eq_mul, (mem_morphisms_iff.mp hr x y).2], ?_⟩
    have hrow : (N.coeff * morphismDifferential N N K) x = N.coeff x := by
      rw [coeff_mul_row_eq hh (K' := N.idMorphism) fun z hz => hKrow z (by omega),
        mul_idMorphism (coeff_mem_morphisms N)]
    rw [boxDifferential_row, map_add_mul_coeff_idMorphism_add_coeff_mul hd hι]
    funext y
    rw [Matrix.add_apply, hrow, add_self_eq_zero_of_charTwo R, Pi.zero_apply]
  choose! ψ hψ hdψ using fun x (hx : h x = n) => hex (r x) (hcyc x hx).1 (hcyc x hx).2
  -- Replace the rows of height `n` by the primitives `ι (idem x) • ψ x`.
  let K' : Matrix X X A := Matrix.of fun x y => if h x = n then ι (N.idem x) * ψ x y else K x y
  have hK'mem : K' ∈ morphisms N N := by
    refine mem_morphisms_iff.mpr fun x y => ?_
    by_cases hx : h x = n
    · have hψy : ψ x y * ι (N.idem y) = ψ x y := by
        simpa only [op_smul_eq_mul] using mem_boxTensor_iff.mp (hψ x hx) y
      simp only [K', Matrix.of_apply, hx, ↓reduceIte]
      exact ⟨by rw [← mul_assoc, (hidem _).eq], by rw [mul_assoc, hψy]⟩
    · simpa only [K', Matrix.of_apply, hx, ↓reduceIte] using mem_morphisms_iff.mp hK x y
  have hcK' : ∀ x, n ≤ h x → (N.coeff * K') x = (N.coeff * K) x := fun x hx =>
    coeff_mul_row_eq hh fun z hz => funext fun y => by simp [K', show h z ≠ n by omega]
  refine ⟨K', hK'mem, fun x hx => ?_⟩
  rw [morphismDifferential_row, hcK' x hx]
  rcases hx.eq_or_lt with hxn | hxn
  · -- At height `n` the new row is a primitive of `r x`, and `r x + δ K x = id x`.
    have hK'x : K' x = ι (N.idem x) • ψ x := by
      funext y
      simp [K', ← hxn]
    have hιr : ι (N.idem x) • r x = r x := funext fun y => (mem_morphisms_iff.mp hr x y).1
    rw [hK'x, boxDifferential_smul hd, hι, zero_smul, zero_add, hdψ x hxn.symm, hιr]
    funext y
    rw [Pi.add_apply, hr_def, Matrix.add_apply, add_assoc, add_self_eq_zero_of_charTwo R,
      add_zero]
  · -- Above height `n` the rows are unchanged.
    have hK'x : K' x = K x := funext fun y => by simp [K', hxn.ne']
    rw [hK'x, ← morphismDifferential_row]
    exact hKrow x hxn

/-- Iterating `exists_morphismDifferential_row_eq_of_succ` downward from the top height: if every
generator has height `< n + m`, some morphism has differential agreeing with the identity
morphism on the rows of height `≥ n`. -/
private theorem exists_morphismDifferential_row_eq (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hex : ∀ φ ∈ N.boxTensor A, N.boxDifferential d φ = 0 →
      ∃ ψ ∈ N.boxTensor A, N.boxDifferential d ψ = φ) (m : ℕ) :
    ∀ n, (∀ x, h x < n + m) → ∃ K ∈ morphisms N N,
      ∀ x, n ≤ h x → morphismDifferential N N K x = N.idMorphism x := by
  induction m with
  | zero => exact fun n hn => ⟨0, zero_mem _, fun x hx => absurd (hn x) (by omega)⟩
  | succ m ih =>
    intro n hn
    obtain ⟨K, hK, hKrow⟩ := ih (n + 1) fun x => by have := hn x; omega
    exact exists_morphismDifferential_row_eq_of_succ hd hidem hι hh hex hK hKrow

/-- **A bounded type `D` structure with acyclic induced module is contractible.** Over a ring of
characteristic two, if the coefficients of `N` strictly increase a height on its generators and
every cycle of the induced module `A ⊠ N` is a boundary, then the identity morphism of `N` is the
differential of a morphism `K` from `N` to itself. -/
theorem exists_mem_morphisms_morphismDifferential_eq_idMorphism (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hex : ker (N.inducedDifferential hd hι) ≤ range (N.inducedDifferential hd hι)) :
    ∃ K ∈ morphisms N N, morphismDifferential N N K = N.idMorphism := by
  have hex' : ∀ φ ∈ N.boxTensor A, N.boxDifferential d φ = 0 →
      ∃ ψ ∈ N.boxTensor A, N.boxDifferential d ψ = φ := by
    intro φ hφ hφ0
    obtain ⟨ψ, hψ⟩ := hex (x := ⟨φ, mem_inducedModule_iff_mem_boxTensor.mpr hφ⟩)
      (mem_ker.mpr (Subtype.ext (by rw [coe_inducedDifferential_apply]; exact hφ0)))
    refine ⟨ψ, mem_inducedModule_iff_mem_boxTensor.mp ψ.property, ?_⟩
    simpa only [coe_inducedDifferential_apply] using congrArg Subtype.val hψ
  obtain ⟨K, hK, hKrow⟩ := exists_morphismDifferential_row_eq hd hidem hι hh hex'
    (Finset.univ.sup h + 1) 0
    fun x => by rw [zero_add]; exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
  exact ⟨K, hK, funext fun x => hKrow x (Nat.zero_le _)⟩

/-- **A contractible type `D` structure has acyclic induced module**: if `∂K = id`, then
`φ ↦ φ ⬝ K` is a contraction of `A ⊠ N`, so every cycle `φ` is the boundary of `φ ⬝ K`. -/
theorem ker_le_range_inducedDifferential_of_morphismDifferential_eq_idMorphism
    (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0) {K : Matrix X X A}
    (hK : K ∈ morphisms N N) (hK' : morphismDifferential N N K = N.idMorphism) :
    ker (N.inducedDifferential hd hι) ≤ range (N.inducedDifferential hd hι) := by
  intro φ hφ
  refine ⟨inducedHom N N ⟨K, hK⟩ φ, Subtype.ext ?_⟩
  have hφ0 : N.boxDifferential d φ = 0 := by
    simpa only [coe_inducedDifferential_apply, ZeroMemClass.coe_zero] using
      congrArg Subtype.val (mem_ker.mp hφ)
  have h := boxDifferential_continuationMap (N := N) (N' := N) hd.isUngradedDGRightModule K
    (φ : X → A)
  rw [hK', continuationMap_idMorphism (mem_inducedModule_iff_mem_boxTensor.mp φ.property),
    hφ0, map_zero, add_zero] at h
  rw [coe_inducedDifferential_apply, coe_inducedHom_apply, h]

/-- **For a bounded type `D` structure, the induced module is acyclic exactly when the structure
is contractible**, that is, when its identity morphism is the differential of a morphism. -/
theorem ker_le_range_inducedDifferential_iff (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    ker (N.inducedDifferential hd hι) ≤ range (N.inducedDifferential hd hι) ↔
      ∃ K ∈ morphisms N N, morphismDifferential N N K = N.idMorphism :=
  ⟨exists_mem_morphisms_morphismDifferential_eq_idMorphism hd hidem hι hh,
    fun ⟨_, hK, hK'⟩ =>
      ker_le_range_inducedDifferential_of_morphismDifferential_eq_idMorphism hd hι hK hK'⟩

end Contraction

/-! ### Homotopy inverses from contractions of mapping cones -/

section Cone

variable [CharP R 2] [DecidableEq X] [DecidableEq X'] {F : Matrix X X' A}
  {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}

/-- **A homomorphism with contractible mapping cone is a homotopy equivalence.** If a morphism `K`
from the mapping cone of `F` to itself has `∂K = id`, then its lower left block
`G = K₂₁` is a homomorphism from `N'` to `N` with `∂K₁₁ = F * G + id` and `∂K₂₂ = G * F + id`,
where `K₁₁` and `K₂₂` are the diagonal blocks of `K`. -/
theorem exists_homotopy_inverse_of_morphismDifferential_cone_eq_idMorphism
    {K : Matrix (X ⊕ X') (X ⊕ X') A} (hK : K ∈ morphisms (cone N N' F hF hF') (cone N N' F hF hF'))
    (hK' : morphismDifferential (cone N N' F hF hF') (cone N N' F hF hF') K =
      (cone N N' F hF hF').idMorphism) :
    ∃ G ∈ morphisms N' N, morphismDifferential N' N G = 0 ∧
      (∃ H ∈ morphisms N N, morphismDifferential N N H = F * G + N.idMorphism) ∧
      ∃ H' ∈ morphisms N' N', morphismDifferential N' N' H' = G * F + N'.idMorphism := by
  rw [← Matrix.fromBlocks_toBlocks K, morphismDifferential_cone_fromBlocks, idMorphism_cone,
    Matrix.fromBlocks_inj] at hK'
  obtain ⟨h₁₁, -, h₂₁, h₂₂⟩ := hK'
  have hKmem (a b : X ⊕ X') := mem_morphisms_iff.mp hK a b
  simp only [cone_idem] at hKmem
  -- In characteristic two, `∂K₁₁ + F * G = id` is `∂K₁₁ = F * G + id`, and likewise for `K₂₂`.
  refine ⟨K.toBlocks₂₁, mem_morphisms_iff.mpr fun x y => hKmem (Sum.inr x) (Sum.inl y), h₂₁,
    ⟨K.toBlocks₁₁, mem_morphisms_iff.mpr fun x y => hKmem (Sum.inl x) (Sum.inl y), ?_⟩,
    K.toBlocks₂₂, mem_morphisms_iff.mpr fun x y => hKmem (Sum.inr x) (Sum.inr y), ?_⟩
  · rw [← h₁₁, add_left_comm, add_self_eq_zero_of_charTwo R, add_zero]
  · rw [← h₂₂, add_left_comm, add_self_eq_zero_of_charTwo R, add_zero]

end Cone

/-! ### Quasi-isomorphisms of bounded type `D` structures -/

section QuasiIso

variable [CharP R 2] {F : Matrix X X' A} {h : X → ℕ} {h' : X' → ℕ}

omit [CharP R 2] in
/-- The mapping cone of a homomorphism between type `D` structures whose coefficients strictly
increase heights `h` and `h'` has coefficients strictly increasing the height that is `h` on `N`
and `h'` shifted above every value of `h` on `N'`. -/
private theorem cone_coeff_ne_zero_lt {hF : F ∈ morphisms N N'}
    {hF' : morphismDifferential N N' F = 0} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) (a b : X ⊕ X')
    (hab : (cone N N' F hF hF').coeff a b ≠ 0) :
    Sum.elim h (fun y => h' y + (Finset.univ.sup h + 1)) a <
      Sum.elim h (fun y => h' y + (Finset.univ.sup h + 1)) b := by
  rw [cone_coeff] at hab
  rcases a with x | x <;> rcases b with y | y
  · exact hh x y hab
  · have := Finset.le_sup (f := h) (Finset.mem_univ x)
    simp only [Sum.elim_inl, Sum.elim_inr]
    omega
  · simp at hab
  · simpa using hh' x y hab

/-- If `φ ↦ φ ⬝ F` is a quasi-isomorphism from `A ⊠ N` to `A ⊠ N'`, the induced module of the
mapping cone of `F` is acyclic: it is the mapping cone of `φ ↦ φ ⬝ F`, with the signs invisible in
characteristic two. -/
private theorem ker_le_range_inducedDifferential_cone (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (hF : F ∈ morphisms N N') (hF' : morphismDifferential N N' F = 0)
    (hbij : Function.Bijective (homologyMap ((inducedHom N N' ⟨F, hF⟩).restrictScalars R)
      (N.inducedDifferential_comp_self hd hι) (N'.inducedDifferential_comp_self hd hι)
      (inducedHom_comp_inducedDifferential hd hι hF'))) :
    ker ((cone N N' F hF hF').inducedDifferential hd hι) ≤
      range ((cone N N' F hF hF').inducedDifferential hd hι) := by
  rw [← ker_le_range_mappingCone_iff] at hbij
  intro Φ hΦ
  have hΦ0 (a : X ⊕ X') := congrFun (congrArg Subtype.val (mem_ker.mp hΦ)) a
  simp only [coe_inducedDifferential_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hΦ0
  -- The components of `Φ` along `N` and `N'`.
  have hΦ (a : X ⊕ X') := mem_inducedModule_iff.mp Φ.property a
  simp only [cone_idem] at hΦ
  let φ : N.inducedModule := ⟨fun x => (Φ : X ⊕ X' → A) (Sum.inl x),
    mem_inducedModule_iff.mpr fun x => hΦ (Sum.inl x)⟩
  let ψ : N'.inducedModule := ⟨fun x => (Φ : X ⊕ X' → A) (Sum.inr x),
    mem_inducedModule_iff.mpr fun x => hΦ (Sum.inr x)⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hbij (x := (φ, ψ)) <| mem_ker.mpr <| by
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))
    · simpa [φ, neg_eq_self_of_charTwo R, boxDifferential_cone_apply_inl] using hΦ0 (Sum.inl y)
    · simpa [φ, ψ, boxDifferential_cone_apply_inr] using hΦ0 (Sum.inr y)
  have ha (y : X) := congrFun (congrArg Subtype.val (congrArg Prod.fst hab)) y
  have hb (y : X') := congrFun (congrArg Subtype.val (congrArg Prod.snd hab)) y
  simp only [mappingCone_apply, neg_eq_self_of_charTwo R, Submodule.coe_add,
    coe_inducedDifferential_apply, coe_inducedHom_apply, Pi.add_apply,
    restrictScalars_apply] at ha hb
  refine ⟨⟨Sum.elim (a : X → A) (b : X' → A), mem_inducedModule_iff.mpr ?_⟩,
    Subtype.ext (funext ?_)⟩
  · rintro (x | x)
    · simpa using mem_inducedModule_iff.mp a.property x
    · simpa using mem_inducedModule_iff.mp b.property x
  · rintro (y | y)
    · simpa [boxDifferential_cone_apply_inl] using ha y
    · simpa [boxDifferential_cone_apply_inr] using hb y

variable [DecidableEq X] [DecidableEq X']

omit [DecidableEq X'] in
/-- In characteristic two, a morphism `T` with `∂T = P * Q + id` gives the chain homotopy
`T_Q ∘ T_P - id = ∂ ∘ T_T + T_T ∘ ∂` on the induced module `A ⊠ N`, where `T_P` is `φ ↦ φ ⬝ P`. -/
private theorem inducedHom_comp_inducedHom_sub_id (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) {P : Matrix X X' A} (hP : P ∈ morphisms N N') {Q : Matrix X' X A}
    (hQ : Q ∈ morphisms N' N) {T : Matrix X X A} (hT : T ∈ morphisms N N)
    (hT' : morphismDifferential N N T = P * Q + N.idMorphism) :
    (inducedHom N' N ⟨Q, hQ⟩).restrictScalars R ∘ₗ (inducedHom N N' ⟨P, hP⟩).restrictScalars R -
        LinearMap.id =
      N.inducedDifferential hd hι ∘ₗ (inducedHom N N ⟨T, hT⟩).restrictScalars R +
        (inducedHom N N ⟨T, hT⟩).restrictScalars R ∘ₗ N.inducedDifferential hd hι := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  have h := boxDifferential_continuationMap (N := N) (N' := N) hd.isUngradedDGRightModule T
    (φ : X → A)
  rw [hT', continuationMap_add, continuationMap_matMul, LinearMap.add_apply, LinearMap.comp_apply,
    continuationMap_idMorphism (mem_inducedModule_iff_mem_boxTensor.mp φ.property)] at h
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    restrictScalars_apply, sub_eq_add_neg, neg_eq_self_of_charTwo R φ, Submodule.coe_add,
    coe_inducedDifferential_apply, coe_inducedHom_apply]
  exact h.symm

/-- **A homotopy equivalence induces a quasi-isomorphism of the induced modules.** If `G` is a
homomorphism from `N'` to `N` with `∂H = F * G + id` and `∂H' = G * F + id`, then
`φ ↦ φ ⬝ F` induces a bijection on the homology of the induced modules. -/
private theorem bijective_homologyMap_inducedHom_of_homotopy (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (hF : F ∈ morphisms N N') (hF' : morphismDifferential N N' F = 0)
    {G : Matrix X' X A} (hG : G ∈ morphisms N' N) (hG' : morphismDifferential N' N G = 0)
    {H : Matrix X X A} (hH : H ∈ morphisms N N)
    (hH' : morphismDifferential N N H = F * G + N.idMorphism) {H' : Matrix X' X' A}
    (hH'm : H' ∈ morphisms N' N') (hH'' : morphismDifferential N' N' H' = G * F + N'.idMorphism) :
    Function.Bijective (homologyMap ((inducedHom N N' ⟨F, hF⟩).restrictScalars R)
      (N.inducedDifferential_comp_self hd hι) (N'.inducedDifferential_comp_self hd hι)
      (inducedHom_comp_inducedDifferential hd hι hF')) := by
  rw [← funext (homologyEquivOfHomotopy_apply ((inducedHom N N' ⟨F, hF⟩).restrictScalars R)
    ((inducedHom N' N ⟨G, hG⟩).restrictScalars R) (N.inducedDifferential_comp_self hd hι)
    (N'.inducedDifferential_comp_self hd hι) (inducedHom_comp_inducedDifferential hd hι hF')
    (inducedHom_comp_inducedDifferential hd hι hG')
    ⟨_, inducedHom_comp_inducedHom_sub_id hd hι hF hG hH hH'⟩
    ⟨_, inducedHom_comp_inducedHom_sub_id hd hι hG hF hH'm hH''⟩)]
  exact LinearEquiv.bijective _

/-- **Quasi-isomorphisms of bounded type `D` structures are homotopy equivalences.** Over a ring of
characteristic two, let `F` be a homomorphism between type `D` structures `N` and `N'` whose
coefficients strictly increase heights on their generators. Then `φ ↦ φ ⬝ F` induces a bijection
on the homology of the induced modules `A ⊠ N → A ⊠ N'` exactly when `F` has a homotopy inverse: a
homomorphism `G` from `N'` to `N` with `∂H = F * G + id` and `∂H' = G * F + id` for some
morphisms `H` and `H'`. -/
theorem bijective_homologyMap_inducedHom_iff (hd : IsUngradedDGAlgebra d)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0) (hF : F ∈ morphisms N N')
    (hF' : morphismDifferential N N' F = 0) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) :
    Function.Bijective (homologyMap ((inducedHom N N' ⟨F, hF⟩).restrictScalars R)
        (N.inducedDifferential_comp_self hd hι) (N'.inducedDifferential_comp_self hd hι)
        (inducedHom_comp_inducedDifferential hd hι hF')) ↔
      ∃ G ∈ morphisms N' N, morphismDifferential N' N G = 0 ∧
        (∃ H ∈ morphisms N N, morphismDifferential N N H = F * G + N.idMorphism) ∧
        ∃ H' ∈ morphisms N' N', morphismDifferential N' N' H' = G * F + N'.idMorphism := by
  refine ⟨fun hbij => ?_, fun ⟨G, hG, hG', ⟨H, hH, hH'⟩, H', hH'm, hH''⟩ =>
    bijective_homologyMap_inducedHom_of_homotopy hd hι hF hF' hG hG' hH hH' hH'm hH''⟩
  obtain ⟨K, hK, hK'⟩ := exists_mem_morphisms_morphismDifferential_eq_idMorphism hd hidem hι
    (cone_coeff_ne_zero_lt (hF := hF) (hF' := hF') hh hh')
    (ker_le_range_inducedDifferential_cone hd hι hF hF' hbij)
  exact exists_homotopy_inverse_of_morphismDifferential_cone_eq_idMorphism hK hK'

/-! ### Quasi-isomorphism invariance of the box tensor product in the type `D` structure -/

variable {M : Type*} [AddCommGroup M] [Module R M] {Mm : UngradedAInfinityRightModule d M}

/-- **The box tensor product preserves quasi-isomorphisms of bounded type `D` structures.** Over a
ring of characteristic two, let `M` be a strictly unital type `A` module whose operations
`m_{k+1}` vanish for `k ≥ K`, and let `F` be a homomorphism between type `D` structures whose
coefficients strictly increase heights on their generators. If `φ ↦ φ ⬝ F` induces a bijection on
the homology of the induced modules `A ⊠ N → A ⊠ N'`, then the map `M ⊠ N → M ⊠ N'` induced by
`F` on the box tensor products over the idempotents induces a bijection on homology. -/
theorem bijective_homologyMap_typeABoxTensorMap (hMm : Mm.IsStrictlyUnital ι)
    (hd : IsUngradedDGAlgebra d) (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) (hF : F ∈ morphisms N N')
    (hF' : morphismDifferential N N' F = 0) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y)
    (hbij : Function.Bijective (homologyMap ((inducedHom N N' ⟨F, hF⟩).restrictScalars R)
      (N.inducedDifferential_comp_self hd hι) (N'.inducedDifferential_comp_self hd hι)
      (inducedHom_comp_inducedDifferential hd hι hF'))) :
    Function.Bijective (homologyMap (typeABoxTensorMap N N' Mm hMm hι hF)
      (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
      (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
      (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF')) := by
  obtain ⟨G, hG, hG', ⟨H, hH, hH'⟩, H', hH'm, hH''⟩ :=
    (bijective_homologyMap_inducedHom_iff hd hidem hι hF hF' hh hh').mp hbij
  rw [← coe_typeABoxTensorHomologyEquiv hMm hι hK hF hF' hG hG' hH hH' hH'm hH'']
  exact LinearEquiv.bijective _

end QuasiIso

end TypeDStructure

end TauCeti
