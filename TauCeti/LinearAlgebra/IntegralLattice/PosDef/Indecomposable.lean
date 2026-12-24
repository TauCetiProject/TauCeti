/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.BilinearForm.Indecomposable
public import TauCeti.LinearAlgebra.IntegralLattice.CoordinatePower
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum

/-!
# Indecomposable positive definite lattices and the isometries of `L ⊕ M`, `L ⊕ L` and `L^ι`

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

If instead `L` and `M` are indecomposable and not isometric, no isometry of `L ⊕ M` can exchange
the two summands, so `O(L ⊕ M) = O(L) × O(M)` and `|O(L ⊕ M)| = |O(L)| · |O(M)|`.

The same argument applies to an orthogonal sum `⊥ i, L i` of a finite family of positive definite
indecomposable lattices: its orthogonal components are the canonical copies of the `L i`, so every
isometry `⊥ i, L i ≅ ⊥ k, M k` onto another such sum is `TauCeti.IntegralLattice.Isometry.piCongr`
of an equivalence of indices and summandwise isometries. For the coordinate power `L^ι` this
identifies `O(L^ι)` as a set with `Sym(ι) × O(L)^ι`, the underlying set of the wreath product
`O(L) ≀ Sym(ι)`, and

```text
|O(L^ι)| = |ι|! · |O(L)|^|ι|.
```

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
* `TauCeti.IntegralLattice.Isometry.mem_range_orthogonalSumHom`: for non-isometric `L` and `M`,
  every isometry of `L ⊕ M` is a product of isometries of `L` and `M`.
* `TauCeti.IntegralLattice.natCard_isometry_orthogonalSum`: `|O(L ⊕ M)| = |O(L)| · |O(M)|` for
  non-isometric `L` and `M`.
* `TauCeti.IntegralLattice.orthComponents_integralForm_pi`: the orthogonal components of
  `⊥ i, L i`, for indecomposable positive definite `L i`, are the summands.
* `TauCeti.IntegralLattice.Isometry.exists_eq_piCongr`: an isometry of orthogonal sums of
  indecomposable positive definite lattices permutes the summands.
* `TauCeti.IntegralLattice.natCard_isometry_coordinatePower`: `|O(L^ι)| = |ι|! · |O(L)|^|ι|`.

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

/-! ## The isometries of `L ⊕ M` and of `L ⊕ L` -/

namespace Isometry

/-- An isometry of orthogonal sums mapping each summand onto the corresponding summand is an
orthogonal sum of isometries. -/
private theorem exists_eq_orthogonalSum_of_map_eq {X Y : Type*} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] {L : IntegralLattice V} {M : IntegralLattice W}
    {L' : IntegralLattice X} {M' : IntegralLattice Y}
    (φ : Isometry (L.orthogonalSum M) (L'.orthogonalSum M'))
    (hA : (LinearMap.range (orthogonalSumInl L M)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInl L' M'))
    (hC : (LinearMap.range (orthogonalSumInr L M)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInr L' M')) :
    ∃ (f : Isometry L L') (g : Isometry M M'), φ = f.orthogonalSum g := by
  refine φ.exists_eq_orthogonalSum (fun a ↦ ?_) (fun b ↦ ?_)
  · obtain ⟨a', ha'⟩ : φ.carrierEquiv (orthogonalSumInl L M a) ∈
        LinearMap.range (orthogonalSumInl L' M') :=
      hA ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ a)
    rw [← ha', orthogonalSumSnd_inl]
  · obtain ⟨b', hb'⟩ : φ.carrierEquiv (orthogonalSumInr L M b) ∈
        LinearMap.range (orthogonalSumInr L' M') :=
      hC ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ b)
    rw [← hb', orthogonalSumFst_inr]

variable {L : IntegralLattice V}

/-- **An isometry of `L ⊕ M` preserves the summands when they are not isometric.** For positive
definite orthogonally indecomposable lattices `L` and `M` admitting no isometry `L ≅ M`, every
isometry of `L ⊕ M` is a product `f ⊕ g` of isometries of `L` and of `M`. -/
theorem mem_range_orthogonalSumHom {M : IntegralLattice W} (hL : L.IsPosDef) (hM : M.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤) (hMi : M.integralForm.IsOrthIndecomposable ⊤)
    (hLM : IsEmpty (Isometry L M)) (φ : Isometry (L.orthogonalSum M) (L.orthogonalSum M)) :
    φ ∈ (orthogonalSumHom L M).range := by
  have hN : (L.orthogonalSum M).IsPosDef := (isPosDef_orthogonalSum_iff L M).mpr ⟨hL, hM⟩
  -- `φ` permutes the orthogonal components of `L ⊕ M`, which are its two summands.
  have himage := LinearMap.BilinForm.IsometryEquiv.image_map_orthComponents
    (L.orthogonalSum M).isSymm_integralForm.isRefl hN.posDef_toQuadraticMap_integralForm
    φ.toIntegralFormIsometryEquiv
  rw [toLinearEquiv_toIntegralFormIsometryEquiv,
    orthComponents_integralForm_orthogonalSum hL hM hLi hMi, Set.image_pair,
    Set.pair_eq_pair_iff] at himage
  rcases himage with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · obtain ⟨f, g, rfl⟩ := exists_eq_orthogonalSum_of_map_eq φ hA hC
    exact ⟨(f, g), orthogonalSumHom_apply L M (f, g)⟩
  -- An exchange of the summands followed by the commutativity isometry would give `L ≅ M`.
  · obtain ⟨f, -, -⟩ := exists_eq_orthogonalSum_of_map_eq (φ.trans (orthogonalSumComm L M))
      (by rw [carrierEquiv_trans, LinearEquiv.coe_trans, Submodule.map_comp, hA,
        map_range_orthogonalSumInr_orthogonalSumComm])
      (by rw [carrierEquiv_trans, LinearEquiv.coe_trans, Submodule.map_comp, hC,
        map_range_orthogonalSumInl_orthogonalSumComm])
    exact hLM.elim f

/-- An isometry of `L ⊕ L` mapping each summand onto itself is a product of isometries of `L`. -/
private theorem mem_range_orthogonalSumHom_of_map_eq
    (φ : Isometry (L.orthogonalSum L) (L.orthogonalSum L))
    (hA : (LinearMap.range (orthogonalSumInl L L)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInl L L))
    (hC : (LinearMap.range (orthogonalSumInr L L)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (orthogonalSumInr L L)) :
    φ ∈ (orthogonalSumHom L L).range := by
  obtain ⟨f, g, rfl⟩ := exists_eq_orthogonalSum_of_map_eq φ hA hC
  exact ⟨(f, g), orthogonalSumHom_apply L L (f, g)⟩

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
    φ.toIntegralFormIsometryEquiv
  rw [toLinearEquiv_toIntegralFormIsometryEquiv,
    orthComponents_integralForm_orthogonalSum hL hL hLi hLi, Set.image_pair,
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

/-- **The isometry group of `L ⊕ L` has order `2 · |O(L)|²`**, the order of the wreath product
`O(L) ≀ S₂`, for a positive definite orthogonally indecomposable lattice `L`. -/
theorem natCard_isometry_orthogonalSum_self {L : IntegralLattice V} (hL : L.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤) :
    Nat.card (Isometry (L.orthogonalSum L) (L.orthogonalSum L)) =
      2 * Nat.card (Isometry L L) ^ 2 := by
  rw [← Subgroup.card_mul_index (Isometry.orthogonalSumHom L L).range,
    Isometry.index_range_orthogonalSumHom hL hLi,
    ← Nat.card_congr (MonoidHom.ofInjective (Isometry.orthogonalSumHom_injective L L)).toEquiv,
    Nat.card_prod]
  ring

/-- **The isometry group of `L ⊕ M` for non-isometric indecomposable summands.** For positive
definite orthogonally indecomposable lattices `L` and `M` admitting no isometry `L ≅ M`, the
componentwise action `O(L) × O(M) →* O(L ⊕ M)` is bijective, so

```text
|O(L ⊕ M)| = |O(L)| · |O(M)|.
```
-/
theorem natCard_isometry_orthogonalSum {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.IsPosDef) (hM : M.IsPosDef) (hLi : L.integralForm.IsOrthIndecomposable ⊤)
    (hMi : M.integralForm.IsOrthIndecomposable ⊤) (hLM : IsEmpty (Isometry L M)) :
    Nat.card (Isometry (L.orthogonalSum M) (L.orthogonalSum M)) =
      Nat.card (Isometry L L) * Nat.card (Isometry M M) := by
  rw [← Nat.card_prod]
  exact (Nat.card_eq_of_bijective _ ⟨Isometry.orthogonalSumHom_injective L M,
    fun φ ↦ Isometry.mem_range_orthogonalSumHom hL hM hLi hMi hLM φ⟩).symm

/-! ## The isometries of an orthogonal sum of a family of indecomposable lattices -/

section Pi

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℚ (X i)]
  {Y : κ → Type*} [∀ k, AddCommGroup (Y k)] [∀ k, Module ℚ (Y k)]
  {L : ∀ i, IntegralLattice (X i)} {M : ∀ k, IntegralLattice (Y k)}

/-- **The orthogonal components of `⊥ i, L i` are its summands.** If every `L i` is positive
definite and orthogonally indecomposable, the decomposition of the orthogonal sum into
indecomposable orthogonal summands given by Eichler's theorem consists of the canonical copies of
the `L i`. -/
theorem orthComponents_integralForm_pi (hL : ∀ i, (L i).IsPosDef)
    (hLi : ∀ i, (L i).integralForm.IsOrthIndecomposable ⊤) :
    (pi L).integralForm.orthComponents = Set.range fun i ↦ LinearMap.range (piSingle L i) := by
  have hN : (pi L).IsPosDef := (isPosDef_pi_iff L).mpr hL
  refine ((LinearMap.BilinForm.eq_orthComponents_iff (pi L).isSymm_integralForm.isRefl
    hN.posDef_toQuadraticMap_integralForm).mpr ⟨?_, ?_, ?_⟩).symm
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [LinearMap.range_eq_map]
    exact (hLi i).map (piSingle_injective L i) fun a b ↦ by
      rw [integralForm_piSingle_left, piProj_piSingle]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    simp [piProj_piSingle_of_ne L hij.symm]
  · refine sSup_range.trans (eq_top_iff.mpr fun p _ ↦ ?_)
    rw [← sum_piSingle_piProj L p]
    exact Submodule.sum_mem_iSup fun i ↦ LinearMap.mem_range_self _ _

/-- The summands of an orthogonal sum of nonzero lattices are distinct submodules. -/
private theorem range_piSingle_injective (hL : ∀ i, (L i).integralForm.IsOrthIndecomposable ⊤) :
    Function.Injective fun i ↦ LinearMap.range (piSingle L i) := by
  intro i j hij
  by_contra hne
  obtain ⟨a, -, ha⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.BilinForm.isOrthIndecomposable_iff.mp (hL i)).1
  obtain ⟨b, hb⟩ : piSingle L i a ∈ LinearMap.range (piSingle L j) :=
    (show LinearMap.range (piSingle L i) = LinearMap.range (piSingle L j) from hij) ▸
      LinearMap.mem_range_self _ a
  have h := congrArg (piProj L i) hb
  rw [piProj_piSingle, piProj_piSingle_of_ne L hne] at h
  exact ha h.symm

namespace Isometry

section Blocks

variable (φ : Isometry (IntegralLattice.pi L) (IntegralLattice.pi M)) {i : ι} {k : κ}

/-- The block `L i → M k` of an isometry of orthogonal sums. -/
private noncomputable def piBlock (i : ι) (k : κ) : L i →ₗ[ℤ] M k :=
  (piProj M k).comp (φ.carrierEquiv.toLinearMap.comp (piSingle L i))

omit [DecidableEq κ] in
private theorem piBlock_apply (a : L i) :
    piBlock φ i k a = piProj M k (φ.carrierEquiv (piSingle L i a)) := (rfl)

/-- An isometry mapping the summand `L i` onto the summand `M k` sends `a` to the inclusion of its
block. -/
private theorem carrierEquiv_piSingle_eq
    (h : (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M k)) (a : L i) :
    φ.carrierEquiv (piSingle L i a) = piSingle M k (piBlock φ i k a) := by
  obtain ⟨b, hb⟩ : φ.carrierEquiv (piSingle L i a) ∈ LinearMap.range (piSingle M k) :=
    h ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ a)
  rw [piBlock_apply, ← hb, piProj_piSingle]

/-- The block of an isometry mapping the summand `L i` onto the summand `M k` is bijective. -/
private theorem bijective_piBlock
    (h : (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M k)) :
    Function.Bijective (piBlock φ i k) := by
  refine ⟨fun a b hab ↦ piSingle_injective L i (φ.carrierEquiv.injective ?_), fun b ↦ ?_⟩
  · rw [carrierEquiv_piSingle_eq φ h, carrierEquiv_piSingle_eq φ h b, hab]
  obtain ⟨_, ⟨a, rfl⟩, hp⟩ :
      piSingle M k b ∈ (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap :=
    h ▸ LinearMap.mem_range_self _ b
  refine ⟨a, ?_⟩
  rw [piBlock_apply, ← LinearEquiv.coe_toLinearMap, hp, piProj_piSingle]

/-- The block of an isometry mapping the summand `L i` onto the summand `M k` preserves the
integral forms. -/
private theorem integralForm_piBlock
    (h : (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M k)) (a b : L i) :
    (M k).integralForm (piBlock φ i k a) (piBlock φ i k b) = (L i).integralForm a b := by
  have hab := φ.carrierEquiv_map_integralForm (piSingle L i a) (piSingle L i b)
  rwa [carrierEquiv_piSingle_eq φ h, carrierEquiv_piSingle_eq φ h b, integralForm_piSingle_left,
    integralForm_piSingle_left, piProj_piSingle, piProj_piSingle] at hab

/-- The isometry `L i → M k` induced by an isometry of orthogonal sums mapping the summand `L i`
onto the summand `M k`. -/
private noncomputable def piBlockIsometry
    (h : (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M k)) : Isometry (L i) (M k) :=
  ofCarrierEquiv (LinearEquiv.ofBijective (piBlock φ i k) (bijective_piBlock φ h))
    fun a b ↦ by simpa only [LinearEquiv.ofBijective_apply] using integralForm_piBlock φ h a b

private theorem carrierEquiv_piBlockIsometry
    (h : (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M k)) (a : L i) :
    (piBlockIsometry φ h).carrierEquiv a = piBlock φ i k a := by
  rw [piBlockIsometry, carrierEquiv_ofCarrierEquiv, LinearEquiv.ofBijective_apply]

end Blocks

/-- An isometry of orthogonal sums of positive definite indecomposable lattices permutes the
summands: it maps the summand `L i` onto the summand `M (σ i)` for an equivalence `σ`. -/
private theorem exists_equiv_map_range_piSingle (hL : ∀ i, (L i).IsPosDef)
    (hLi : ∀ i, (L i).integralForm.IsOrthIndecomposable ⊤)
    (hMi : ∀ k, (M k).integralForm.IsOrthIndecomposable ⊤)
    (φ : Isometry (IntegralLattice.pi L) (IntegralLattice.pi M)) :
    ∃ σ : ι ≃ κ, ∀ i, (LinearMap.range (piSingle L i)).map φ.carrierEquiv.toLinearMap =
      LinearMap.range (piSingle M (σ i)) := by
  have hN : (IntegralLattice.pi L).IsPosDef := (isPosDef_pi_iff L).mpr hL
  have hM : ∀ k, (M k).IsPosDef := (isPosDef_pi_iff M).mp (φ.isPosDef_iff.mp hN)
  -- `φ` permutes the orthogonal components, which are the summands on both sides.
  have himage := LinearMap.BilinForm.IsometryEquiv.image_map_orthComponents
    (IntegralLattice.pi L).isSymm_integralForm.isRefl hN.posDef_toQuadraticMap_integralForm
    φ.toIntegralFormIsometryEquiv
  rw [toLinearEquiv_toIntegralFormIsometryEquiv, orthComponents_integralForm_pi hL hLi,
    orthComponents_integralForm_pi hM hMi, ← Set.range_comp] at himage
  choose σ hσ using fun i ↦ himage.subset (Set.mem_range_self i)
  have hinj : Function.Injective σ := fun i j hij ↦ range_piSingle_injective hLi <|
    Submodule.map_injective_of_injective φ.carrierEquiv.injective ((hσ i).symm.trans
      ((congrArg (fun k ↦ LinearMap.range (piSingle M k)) hij).trans (hσ j)))
  have hsurj : Function.Surjective σ := fun k ↦ by
    obtain ⟨i, hi⟩ := himage.symm.subset (Set.mem_range_self k)
    exact ⟨i, range_piSingle_injective hMi ((hσ i).trans hi)⟩
  exact ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, fun i ↦ (hσ i).symm⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- **An isometry of orthogonal sums of indecomposable lattices permutes the summands.** If the
`L i` are positive definite and the `L i` and `M k` are orthogonally indecomposable, every isometry
`⊥ i, L i ≅ ⊥ k, M k` is `Isometry.piCongr σ f` for an equivalence of indices `σ : ι ≃ κ` and
isometries `f i : L i ≅ M (σ i)`: it maps each summand onto a summand. -/
theorem exists_eq_piCongr (hL : ∀ i, (L i).IsPosDef)
    (hLi : ∀ i, (L i).integralForm.IsOrthIndecomposable ⊤)
    (hMi : ∀ k, (M k).integralForm.IsOrthIndecomposable ⊤)
    (φ : Isometry (IntegralLattice.pi L) (IntegralLattice.pi M)) :
    ∃ (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M (σ i))), φ = piCongr σ f := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_map_range_piSingle hL hLi hMi φ
  refine ⟨σ, fun i ↦ piBlockIsometry φ (hσ i),
    carrierEquiv_injective (LinearEquiv.ext fun p ↦ ?_)⟩
  rw [← sum_piSingle_piProj L p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [carrierEquiv_piSingle_eq φ (hσ i), piCongr_carrierEquiv_piSingle,
    carrierEquiv_piBlockIsometry]

end Isometry

end Pi

/-- **The isometry group of a coordinate power of an indecomposable lattice.** For a positive
definite orthogonally indecomposable lattice `L` and a finite type `ι`, every isometry of `L^ι`
permutes the `ι` copies of `L` and acts on each by an isometry of `L`, so

```text
|O(L^ι)| = |ι|! · |O(L)|^|ι|,
```

the order of the wreath product `O(L) ≀ Sym(ι)`. -/
theorem natCard_isometry_coordinatePower {L : IntegralLattice V} (hL : L.IsPosDef)
    (hLi : L.integralForm.IsOrthIndecomposable ⊤) (ι : Type*) [Fintype ι] :
    Nat.card (Isometry (L.coordinatePower ι) (L.coordinatePower ι)) =
      (Fintype.card ι).factorial * Nat.card (Isometry L L) ^ Fintype.card ι := by
  classical
  obtain ⟨x, -, hx⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.BilinForm.isOrthIndecomposable_iff.mp hLi).1
  have : Nontrivial V := ⟨⟨(x : V), 0, fun h ↦ hx (Subtype.ext h)⟩⟩
  -- A pair `(σ, f)` acts by `Isometry.piCongr σ f`, and this is a bijection onto `O(L^ι)`.
  have hbij : Function.Bijective fun p : Equiv.Perm ι × (ι → Isometry L L) ↦
      Isometry.piCongr (M' := fun _ : ι ↦ L) p.1 p.2 := by
    refine ⟨fun ⟨σ, f⟩ ⟨τ, g⟩ h ↦ ?_, fun φ ↦ ?_⟩
    · obtain rfl := Isometry.eq_of_piCongr_eq h
      exact Prod.ext rfl (Isometry.piCongr_injective σ h)
    · obtain ⟨σ, f, rfl⟩ :=
        Isometry.exists_eq_piCongr (fun _ ↦ hL) (fun _ ↦ hLi) (fun _ ↦ hLi) φ
      exact ⟨(σ, f), rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_prod, Nat.card_perm, Nat.card_fun,
    Nat.card_eq_fintype_card]

end TauCeti.IntegralLattice
