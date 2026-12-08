/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.BilinearForm.Indecomposable
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum

/-!
# Indecomposable positive definite lattices and the isometries of `L ⊕ L`

A positive definite lattice is *indecomposable* when its integral form is orthogonally
indecomposable (`LinearMap.BilinForm.IsOrthIndecomposable`): the carrier is not the sum of two
nonzero orthogonal sublattices. By Eichler's theorem
(`LinearMap.BilinForm.eq_orthComponents_iff`) a positive definite lattice decomposes into
indecomposable orthogonal summands in exactly one way, and an isometry permutes these summands
(`LinearMap.BilinForm.IsometryEquiv.image_map_orthComponents`).

For an orthogonal sum `L ⊕ M` of two indecomposable positive definite lattices, the summands are the
two canonical copies of `L` and `M`. Hence an isometry of `L ⊕ L` either maps each copy of `L` onto
itself, and is then a product `f ⊕ g` of isometries of `L`
(`TauCeti.IntegralLattice.Isometry.exists_eq_orthogonalSum`), or exchanges the two copies, and is
then such a product composed with the exchange. The subgroup `O(L) × O(L)` of `O(L ⊕ L)` therefore
has index two, and

```text
|O(L ⊕ L)| = 2 · |O(L)|²,
```

the order of the wreath product `O(L) ≀ S₂`. Indecomposability is needed: for the standard lattice
`ℤ`, the sum `ℤ ⊕ ℤ` has isometry group of order `8 = 2 · 2²`, but `ℤ²` itself decomposes, and
`O(ℤ² ⊕ ℤ²) = O(ℤ⁴)` has order `2⁴ · 4! = 384`, not `2 · 8² = 128`.

The indecomposability of a lattice is usually checked on roots: a vector of norm `2` in an even
positive definite lattice is orthogonally irreducible
(`TauCeti.IntegralLattice.IsPosDef.isOrthIrreducible_of_mem_vectorsOfNorm_two`), so a lattice
spanned by roots whose non-orthogonality graph is connected, such as the simple roots of a
connected Dynkin diagram, is indecomposable
(`LinearMap.BilinForm.isOrthIndecomposable_top_of_connected`).

## Main results

* `TauCeti.IntegralLattice.IsPosDef.isOrthIrreducible_of_mem_vectorsOfNorm_two`: the roots of an
  even positive definite lattice are orthogonally irreducible.
* `TauCeti.IntegralLattice.orthComponents_integralForm_orthogonalSum`: the orthogonal components
  of `L ⊕ M`, for indecomposable positive definite `L` and `M`, are the two summands.
* `TauCeti.IntegralLattice.Isometry.mem_range_orthogonalSumHom_or_mul_orthogonalSumComm_mem`: an
  isometry of `L ⊕ L` is a product of isometries of `L`, possibly composed with the exchange.
* `TauCeti.IntegralLattice.Isometry.index_range_orthogonalSumHom`: `O(L) × O(L)` has index two in
  `O(L ⊕ L)`.
* `TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_self`: `|O(L ⊕ L)| = 2 · |O(L)|²`.

## References

* M. Eichler, *Note zur Theorie der Kristallgitter*, Math. Ann. 125 (1952), 51–55.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II, §6.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 16, §1.
-/

public section

open Module

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-! ## Roots are orthogonally irreducible -/

/-- **A root of an even positive definite lattice is orthogonally irreducible**: a vector of norm
`2` is not the sum of two nonzero orthogonal lattice vectors, since each of them would have norm at
least `2`. -/
theorem IsPosDef.isOrthIrreducible_of_mem_vectorsOfNorm_two {L : IntegralLattice V}
    (hL : L.IsPosDef) (he : L.IsEven) {x : L} (hx : x ∈ L.vectorsOfNorm 2) :
    L.integralForm.IsOrthIrreducible x := by
  have h2 : L.integralNorm x = 2 := by
    simpa using (L.mem_vectorsOfNorm_natCast (n := 2)).mp (by simpa using hx)
  refine LinearMap.BilinForm.isOrthIrreducible_iff.mpr
    ⟨fun h0 ↦ by simp [h0] at h2, fun y z hyz horth ↦ ?_⟩
  by_contra! h
  rw [← hyz, integralNorm_add, horth] at h2
  have hy := hL.two_le_integralNorm he h.1
  have hz := hL.two_le_integralNorm he h.2
  omega

/-! ## The orthogonal components of an orthogonal sum -/

/-- **The orthogonal components of `L ⊕ M` are its summands.** If `L` and `M` are positive definite
and orthogonally indecomposable, the decomposition of `L ⊕ M` into indecomposable orthogonal
summands given by Eichler's theorem consists of the two canonical copies of `L` and `M`. -/
theorem orthComponents_integralForm_orthogonalSum {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.IsPosDef) (hM : M.IsPosDef) (hLi : L.integralForm.IsOrthIndecomposable ⊤)
    (hMi : M.integralForm.IsOrthIndecomposable ⊤) :
    (L.orthogonalSum M).integralForm.orthComponents =
      {LinearMap.range (orthogonalSumInl L M), LinearMap.range (orthogonalSumInr L M)} := by
  have hN : (L.orthogonalSum M).IsPosDef := (isPosDef_orthogonalSum_iff L M).mpr ⟨hL, hM⟩
  refine ((LinearMap.BilinForm.eq_orthComponents_iff
    (L.orthogonalSum M).isSymm_integralForm.isRefl
    hN.posDef_toQuadraticMap_integralForm).mpr ⟨?_, ?_, ?_⟩).symm
  · rintro _ (rfl | rfl) <;> rw [LinearMap.range_eq_map]
    · exact hLi.map (orthogonalSumInl_injective L M) fun x y ↦ by
        simp [integralForm_orthogonalSum]
    · exact hMi.map (orthogonalSumInr_injective L M) fun x y ↦ by
        simp [integralForm_orthogonalSum]
  · refine Set.pairwise_pair.mpr fun _ ↦ ⟨?_, ?_⟩ <;>
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ <;>
      simp [integralForm_orthogonalSum]
  · refine sSup_pair.trans (eq_top_iff.mpr fun p _ ↦ ?_)
    rw [← orthogonalSumInl_fst_add_inr_snd_eq L M p]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

/-! ## The isometries of `L ⊕ L` -/

namespace Isometry

variable {L : IntegralLattice V}

/-- An isometry of `L ⊕ L` mapping each summand onto itself is a product of isometries of `L`. -/
private theorem mem_range_orthogonalSumHom_of_map_eq
    (φ : Isometry (L.orthogonalSum L) (L.orthogonalSum L))
    (hA : (LinearMap.range (orthogonalSumInl L L)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInl L L))
    (hC : (LinearMap.range (orthogonalSumInr L L)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInr L L)) :
    φ ∈ (orthogonalSumHom L L).range := by
  have h₁ (a : L) : orthogonalSumSnd L L (φ.carrierEquiv (orthogonalSumInl L L a)) = 0 := by
    obtain ⟨a', ha'⟩ : φ.carrierEquiv (orthogonalSumInl L L a) ∈
        LinearMap.range (orthogonalSumInl L L) :=
      hA ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ a)
    rw [← ha', orthogonalSumSnd_inl]
  have h₂ (b : L) : orthogonalSumFst L L (φ.carrierEquiv (orthogonalSumInr L L b)) = 0 := by
    obtain ⟨b', hb'⟩ : φ.carrierEquiv (orthogonalSumInr L L b) ∈
        LinearMap.range (orthogonalSumInr L L) :=
      hC ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ b)
    rw [← hb', orthogonalSumFst_inr]
  obtain ⟨f, g, rfl⟩ := φ.exists_eq_orthogonalSum h₁ h₂
  exact ⟨(f, g), orthogonalSumHom_apply L L (f, g)⟩

/-- The exchange of the two summands of `L ⊕ L` maps the first summand onto the second. -/
private theorem map_range_orthogonalSumInl_orthogonalSumComm :
    (LinearMap.range (orthogonalSumInl L L)).map (orthogonalSumComm L L).carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInr L L) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (orthogonalSumComm_carrierEquiv_inl L L a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, orthogonalSumComm_carrierEquiv_inl L L a⟩

/-- The exchange of the two summands of `L ⊕ L` maps the second summand onto the first. -/
private theorem map_range_orthogonalSumInr_orthogonalSumComm :
    (LinearMap.range (orthogonalSumInr L L)).map (orthogonalSumComm L L).carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInl L L) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (orthogonalSumComm_carrierEquiv_inr L L a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, orthogonalSumComm_carrierEquiv_inr L L a⟩

/-- **An isometry of `L ⊕ L` preserves or exchanges the two summands.** For a positive definite
orthogonally indecomposable lattice `L`, every isometry `φ` of `L ⊕ L` is a product `f ⊕ g` of
isometries of `L`, or `φ * σ` is such a product, where `σ` exchanges the two summands. -/
theorem mem_range_orthogonalSumHom_or_mul_orthogonalSumComm_mem (hL : L.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤)
    (φ : Isometry (L.orthogonalSum L) (L.orthogonalSum L)) :
    φ ∈ (orthogonalSumHom L L).range ∨
      φ * orthogonalSumComm L L ∈ (orthogonalSumHom L L).range := by
  have hN : (L.orthogonalSum L).IsPosDef := (isPosDef_orthogonalSum_iff L L).mpr ⟨hL, hL⟩
  -- `φ` permutes the orthogonal components of `L ⊕ L`, which are its two summands.
  have himage := LinearMap.BilinForm.IsometryEquiv.image_map_orthComponents
    (L.orthogonalSum L).isSymm_integralForm.isRefl hN.posDef_toQuadraticMap_integralForm
    { φ.carrierEquiv with map_app' := φ.carrierEquiv_map_integralForm }
  rw [orthComponents_integralForm_orthogonalSum hL hL hLi hLi, Set.image_pair,
    Set.pair_eq_pair_iff] at himage
  rcases himage with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact Or.inl (mem_range_orthogonalSumHom_of_map_eq φ hA hC)
  · refine Or.inr (mem_range_orthogonalSumHom_of_map_eq _ ?_ ?_) <;>
      rw [mul_def, carrierEquiv_trans, LinearEquiv.coe_trans, Submodule.map_comp]
    · rw [map_range_orthogonalSumInl_orthogonalSumComm, hC]
    · rw [map_range_orthogonalSumInr_orthogonalSumComm, hA]

/-- **`O(L) × O(L)` has index two in `O(L ⊕ L)`.** For a positive definite orthogonally
indecomposable lattice `L`, the isometries of `L ⊕ L` preserving both summands form a subgroup of
index two, whose other coset consists of the isometries exchanging the summands. -/
theorem index_range_orthogonalSumHom (hL : L.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤) : (orthogonalSumHom L L).range.index = 2 := by
  -- `L` has a nonzero vector, so the exchange of the summands is not a product.
  obtain ⟨x, -, hx⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.BilinForm.isOrthIndecomposable_iff.mp hLi).1
  have : Nontrivial V := ⟨⟨(x : V), 0, fun h ↦ hx (Subtype.ext h)⟩⟩
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    ⟨_, orthogonalSumComm_notMem_range_orthogonalSumHom L, fun φ ↦ ?_⟩
  exact (mem_range_orthogonalSumHom_or_mul_orthogonalSumComm_mem hL hLi φ).symm

end Isometry

/-- **The isometry group of `L ⊕ L` is the wreath product `O(L) ≀ S₂`.** For a positive definite
orthogonally indecomposable lattice `L`, `|O(L ⊕ L)| = 2 · |O(L)|²`. -/
theorem natCard_isometry_orthogonalSum_self {L : IntegralLattice V} (hL : L.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤) :
    Nat.card (Isometry (L.orthogonalSum L) (L.orthogonalSum L)) =
      2 * Nat.card (Isometry L L) ^ 2 := by
  rw [← Subgroup.card_mul_index (Isometry.orthogonalSumHom L L).range,
    Isometry.index_range_orthogonalSumHom hL hLi,
    ← Nat.card_congr (MonoidHom.ofInjective (Isometry.orthogonalSumHom_injective L L)).toEquiv,
    Nat.card_prod]
  ring

end TauCeti.IntegralLattice
