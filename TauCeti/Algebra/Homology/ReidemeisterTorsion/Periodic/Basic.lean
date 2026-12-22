/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.Periodic.Basic
public import TauCeti.Algebra.Homology.Periodic.ModuleCat
public import TauCeti.Algebra.Homology.Periodic.Shift
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The torsion of a based two-periodic complex over a field

A two-periodic complex `C` over a field `F` is a complex for the shape `ComplexShape.up (ZMod 2)`:
an even space `C₀`, an odd space `C₁`, and differentials `d₀ : C₀ → C₁` and `d₁ : C₁ → C₀` with
`d₁ d₀ = 0` and `d₀ d₁ = 0`. Fix an ordered basis `c i : Basis (Fin (n i)) F (C.X i)` of each of
the two spaces. Write `B₀ ⊆ C₀` and `B₁ ⊆ C₁` for the boundaries, the images of `d₁` and `d₀`.

When `C` is acyclic, in each degree `j` the sequence `0 → Bⱼ → Cⱼ → Bⱼ₊₁ → 0` is short exact, so
a basis `bⱼ` of `Bⱼ` followed by lifts `sⱼ` of a basis `bⱼ₊₁` of `Bⱼ₊₁` is an ordered basis of
`Cⱼ`. Its determinant with respect to `c j` is the *bracket* `[bⱼ sⱼ / cⱼ]`
(`HomologicalComplex.torsionBracket`, shared with the torsion of `ℤ`-graded complexes), and the
torsion of `C` is

`τ(C) = [b₁ s₁ / c₁] · [b₀ s₀ / c₀]⁻¹`

(`HomologicalComplex.parityTorsion`), the odd bracket over the even one; it is `0` when `C` is not
acyclic. The product does not depend on the boundary bases nor on the lifts
(`HomologicalComplex.parityTorsion_eq`): the lifts do not change the brackets, and changing `b₀`
or `b₁` multiplies both brackets by the same determinant, because each boundary space appears in
both degrees. Unlike the torsion of a `ℤ`-graded complex, no boundedness condition is needed.

The normalization is that of the `ℤ`-graded torsion
`HomologicalComplex.reidemeisterTorsion`, in which the bracket of degree `i` carries the exponent
`(-1) ^ (i + 1)`. An acyclic complex with `d₀ = 0` has torsion the inverse of the determinant of
`d₁ : C₁ → C₀` (`HomologicalComplex.parityTorsion_of_d_zero_one`); for instance multiplication by
`a ≠ 0` on `F`, from the odd to the even degree, has torsion `a⁻¹`. Dually, an acyclic complex with
`d₁ = 0` has torsion the determinant of `d₀` (`HomologicalComplex.parityTorsion_of_d_one_zero`),
and the zero complex has torsion `1` (`HomologicalComplex.parityTorsion_eq_one`). A complex
that is not acyclic has torsion `0`, and the torsion of an acyclic complex is nonzero
(`HomologicalComplex.parityTorsion_eq_zero_iff`). In particular the torsion is `0` when the even and
odd bases have different sizes (`HomologicalComplex.parityTorsion_eq_zero_of_ne`). Acyclicity
only depends on dimensions: two based complexes with bases of the same lengths, whose boundaries
`B₀` and `B₁` have the same total dimension, are acyclic together
(`HomologicalComplex.acyclic_iff_of_finrank_range_add_eq`).

Replacing the bases `c i` by `c' i` multiplies the torsion by `[c'₀ / c₀] · [c'₁ / c₁]⁻¹`, where
`[c'ᵢ / cᵢ]` is the determinant of `c' i` with respect to `c i`
(`HomologicalComplex.parityTorsion_eq_mul_det`). In particular reordering the bases multiplies the
torsion by a sign, and rescaling the basis vectors by units multiplies it by a monomial in those
units; these are the ambiguities of torsion invariants defined from bases chosen up to signs and
deck transformations.

Linear equivalences `e₀ : C₀ ≃ D₀` and `e₁ : C₁ ≃ D₁` intertwining the differentials of `C` and of
another complex `D` up to a nonzero scalar `u` transport the torsion:
`τ(D, e c) = τ(C, c) · u ^ q / u ^ p`, where `p` and `q` are the ranks of `d₁ : C₁ → C₀` and
`d₀ : C₀ → C₁` (`HomologicalComplex.parityTorsion_eq_mul_of_linearEquiv`). In particular the
torsion is invariant under isomorphisms of based complexes (`HomologicalComplex.parityTorsion_map`).
Combined with the basis-change formula, for an isomorphism `e : C ≅ D` and arbitrary bases `c' i`
of `D`, if `Aᵢ` is the matrix of `eᵢ : Cᵢ → Dᵢ` in the bases `c i` and `c' i`, then
`τ(C, c) = τ(D, c') · det (A₀) · det (A₁)⁻¹`
(`HomologicalComplex.parityTorsion_eq_mul_det_toMatrix`).
If instead the equivalences exchange the parities, `e₀ : C₁ ≃ D₀` and `e₁ : C₀ ≃ D₁`, the odd
bracket of `D` is the even bracket of `C` and conversely, so the torsion is inverted:
`τ(D, e c) = τ(C, c)⁻¹ · u ^ p / u ^ q`
(`HomologicalComplex.parityTorsion_eq_inv_mul_of_linearEquiv`). The shift `C⟦k⟧`, whose term in
degree `i` is `Cᵢ₊ₖ` and whose differentials are multiplied by `(-1) ^ k`, is of the first kind for
even `k` and of the second kind for odd `k`. Hence an even shift does not change the torsion
(`HomologicalComplex.parityTorsion_shift_of_even`), and an odd shift, such as the parity shift
`C⟦1⟧` exchanging the even and odd terms, turns it into `(-1) ^ n₀ · τ(C, c)⁻¹`, where `n₀` is the
dimension of `C₀` (`HomologicalComplex.parityTorsion_shift_of_odd`).

The torsion is multiplicative in short exact sequences
(`HomologicalComplex.parityTorsion_eq_mul_of_shortExact`), as for `ℤ`-graded complexes: if
`0 → C₁ → C₂ → C₃ → 0` is a short exact sequence of two-periodic complexes with `C₁` and `C₃`
acyclic, and the bases of `C₂` are the images of the bases of `C₁` followed by lifts of the bases of
`C₃`, then `τ(C₂) = ε · τ(C₁) · τ(C₃)`, where
`ε = (-1) ^ (dim B₃,₁ · dim B₁,₀ + dim B₃,₀ · dim B₁,₁)` is the sign of the exchange, in each
degree, of the boundaries of `C₃` with the lifts of the boundaries of `C₁`, and `Bₖ,ᵢ ⊆ Cₖ,ᵢ` is
the image of the differential into degree `i`. Each bracket of `C₂` is computed with boundary bases
made of the boundaries of `C₁` followed by lifts of the boundaries of `C₃`
(`HomologicalComplex.torsionBracket_shortExactBoundaryBasis`). When the sequence splits no
acyclicity is needed (`HomologicalComplex.parityTorsion_eq_mul_of_splitting`), and in particular
the torsion of a direct sum `C₁ ⊞ C₃`, based by the bases of `C₁` followed by those of `C₃`, is
`ε · τ(C₁) · τ(C₃)` (`HomologicalComplex.parityTorsion_biprod`).

The torsion is compatible with scalar extension along a homomorphism of fields `φ : F →+* K`
(`HomologicalComplex.map_parityTorsion`): if `D` is a two-periodic complex over `K` with bases
`e i` in which the matrices of the differentials are the images under `φ` of those of `C`, then
`τ(D) = φ(τ(C))`. Torsions of two-periodic complexes over Novikov rings, read in each field
component of a total quotient ring through this compatibility
(`HomologicalComplex.componentwiseParityTorsion`), are the Floer analogues of the Reidemeister
torsion of a closed manifold.

## Main declarations

* `HomologicalComplex.parityTorsion`: the torsion of a based two-periodic complex.
* `HomologicalComplex.parityTorsion_eq`: the torsion of an acyclic complex is the quotient of the
  brackets for any boundary bases and lifts.
* `HomologicalComplex.parityTorsion_eq_zero_iff`: the torsion vanishes exactly when the complex is
  not acyclic.
* `HomologicalComplex.parityTorsion_eq_zero_of_ne`: the torsion vanishes when the even and odd
  bases have different sizes.
* `HomologicalComplex.acyclic_iff_of_finrank_range_add_eq`: two based complexes with bases of the
  same lengths, whose boundaries have the same total dimension, are acyclic together.
* `HomologicalComplex.parityTorsion_eq_mul_det`: the change of the torsion under a change of the
  bases.
* `HomologicalComplex.parityTorsion_reindex`, `HomologicalComplex.parityTorsion_eq_reindex_mul`,
  `HomologicalComplex.parityTorsion_unitsSMul`: the change of the torsion under a reordering, read
  in either direction, and under a rescaling by units, of the bases.
* `HomologicalComplex.parityTorsion_of_d_zero_one`,
  `HomologicalComplex.parityTorsion_of_d_one_zero`: the torsion when one differential vanishes.
* `HomologicalComplex.parityTorsion_eq_one`: the zero complex has torsion `1`.
* `HomologicalComplex.parityTorsion_eq_mul_of_linearEquiv`,
  `HomologicalComplex.parityTorsion_eq_inv_mul_of_linearEquiv`: the torsion under linear
  equivalences intertwining the differentials up to a scalar, preserving or exchanging the parities.
* `HomologicalComplex.parityTorsion_map`: the torsion is invariant under isomorphisms of based
  complexes.
* `HomologicalComplex.parityTorsion_eq_mul_det_toMatrix`: the change of the torsion under an
  isomorphism of complexes with arbitrary bases.
* `HomologicalComplex.parityTorsion_shift_of_even`, `HomologicalComplex.parityTorsion_shift_of_odd`:
  the torsion of a shifted complex; the parity shift inverts the torsion up to the sign `(-1) ^ n₀`.
* `HomologicalComplex.parityTorsion_eq_mul_of_shortExact`: the multiplicativity of the torsion in
  a based short exact sequence of acyclic two-periodic complexes.
* `HomologicalComplex.parityTorsion_eq_mul_of_splitting`: the multiplicativity of the torsion in a
  based split short exact sequence, with no acyclicity hypothesis.
* `HomologicalComplex.parityTorsion_biprod`: the torsion of a direct sum of based two-periodic
  complexes.
* `HomologicalComplex.map_parityTorsion`: the torsion of the scalar extension of a based
  two-periodic complex along a homomorphism of fields is the image of its torsion.

## References

* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori, I*,
  J. Symplectic Geom. 3 (2005), §2.
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
-/

public section

noncomputable section

open CategoryTheory Module
open CochainComplex (prev_zmod_two_zero next_zmod_two_zero prev_zmod_two_one next_zmod_two_one)

namespace HomologicalComplex

variable {F : Type*} [Field F] {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))

section Torsion

variable (C)

/-- The torsion of a two-periodic complex of vector spaces with ordered bases `c 0` of the even
space and `c 1` of the odd space: the quotient `[b₁ s₁ / c₁] · [b₀ s₀ / c₀]⁻¹` of the odd bracket
by the even bracket when `C` is acyclic, for a choice of bases `b₀`, `b₁` of the boundaries and
lifts `s₀`, `s₁`, and `0` otherwise. The quotient does not depend on these choices
(`parityTorsion_eq`). -/
def parityTorsion : F := by
  classical
  exact if h : C.Acyclic then
    torsionBracket c prev_zmod_two_one next_zmod_two_one (h 1)
        (chosenBoundaryBasis C c 0 1) (chosenBoundaryBasis C c 1 0) (chosenBoundaryLift C c 1 0)
        (chosenBoundaryLift_spec C c 1 0) *
      (torsionBracket c prev_zmod_two_zero next_zmod_two_zero (h 0)
        (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1) (chosenBoundaryLift C c 0 1)
        (chosenBoundaryLift_spec C c 0 1))⁻¹
  else 0

/-- The torsion of a complex that is not acyclic is `0`. -/
@[simp]
theorem parityTorsion_of_not_acyclic (h : ¬C.Acyclic) : C.parityTorsion c = 0 := by
  simp [parityTorsion, h]

variable {C c}

/-- The torsion of an acyclic two-periodic complex is the quotient
`[b₁ s₁ / c₁] · [b₀ s₀ / c₀]⁻¹` of its odd bracket by its even bracket, for any bases `b₀` of the
even boundaries `B₀ = im d₁` and `b₁` of the odd boundaries `B₁ = im d₀`, and any lifts `s₁` of
`b₀` through `d₁` and `s₀` of `b₁` through `d₀`. -/
theorem parityTorsion_eq (h : C.Acyclic) {p q : ℕ}
    (b₀ : Basis (Fin p) F (LinearMap.range (C.d 1 0).hom))
    (b₁ : Basis (Fin q) F (LinearMap.range (C.d 0 1).hom))
    (s₀ : Fin q → C.X 0) (hs₀ : ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l)
    (s₁ : Fin p → C.X 1) (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l) :
    C.parityTorsion c =
      torsionBracket c prev_zmod_two_one next_zmod_two_one (h 1) b₁ b₀ s₁ hs₁ *
        (torsionBracket c prev_zmod_two_zero next_zmod_two_zero (h 0) b₀ b₁ s₀ hs₀)⁻¹ := by
  have hp : finrank F (LinearMap.range (C.d 1 0).hom) = p := by
    rw [finrank_eq_card_basis b₀, Fintype.card_fin]
  have hq : finrank F (LinearMap.range (C.d 0 1).hom) = q := by
    rw [finrank_eq_card_basis b₁, Fintype.card_fin]
  -- Reindex the chosen boundary bases to `Fin p` and `Fin q`, then replace them by `b₀` and `b₁`
  -- and the chosen lifts by `s₀` and `s₁`.
  rw [parityTorsion, dite_eq_left h,
    ← torsionBracket_reindex c _ _ (h 1) _ _ _ (chosenBoundaryLift_spec C c 1 0) hq hp,
    ← torsionBracket_reindex c _ _ (h 0) _ _ _ (chosenBoundaryLift_spec C c 0 1) hp hq,
    torsionBracket_eq_mul c _ _ (h 1) b₁ b₀ s₁ hs₁,
    torsionBracket_eq_mul c _ _ (h 0) b₀ b₁ s₀ hs₀]
  -- Both brackets are multiplied by the same nonzero product of determinants, which cancels.
  have h₀ := (b₀.isUnit_det ((chosenBoundaryBasis C c 1 0).reindex (finCongr hp))).ne_zero
  have h₁ := (b₁.isUnit_det ((chosenBoundaryBasis C c 0 1).reindex (finCongr hq))).ne_zero
  field_simp

/-- The torsion of an acyclic two-periodic complex is nonzero. -/
theorem parityTorsion_ne_zero (h : C.Acyclic) : C.parityTorsion c ≠ 0 := by
  rw [parityTorsion, dite_eq_left h]
  exact mul_ne_zero (torsionBracket_ne_zero c _ _ _ _ _ _ _)
    (inv_ne_zero (torsionBracket_ne_zero c _ _ _ _ _ _ _))

/-- The torsion of a based two-periodic complex vanishes if and only if the complex is not
acyclic. -/
@[simp]
theorem parityTorsion_eq_zero_iff : C.parityTorsion c = 0 ↔ ¬C.Acyclic :=
  ⟨fun h₀ h ↦ parityTorsion_ne_zero h h₀, parityTorsion_of_not_acyclic C c⟩

/-- A based two-periodic complex whose even and odd bases have different sizes is not acyclic,
since the two terms of an acyclic complex have the same dimension
(`HomologicalComplex.finrank_X_zero_eq_finrank_X_one_of_acyclic`), so its torsion is `0`. -/
theorem parityTorsion_eq_zero_of_ne (h : n 0 ≠ n 1) : C.parityTorsion c = 0 :=
  parityTorsion_of_not_acyclic C c fun hC ↦ h <| by
    have := Module.Finite.of_basis (c 0)
    simpa [Module.finrank_eq_card_basis (c 0), Module.finrank_eq_card_basis (c 1)] using
      finrank_X_zero_eq_finrank_X_one_of_acyclic hC

end Torsion

section Acyclic

variable {D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}

/-- Two based two-periodic complexes, with bases of the same lengths, whose boundaries in the two
degrees have the same total dimension are acyclic together. -/
theorem acyclic_iff_of_finrank_range_add_eq (c : ∀ i, Basis (Fin (n i)) F (C.X i))
    (e : ∀ i, Basis (Fin (n i)) F (D.X i))
    (hd : finrank F (LinearMap.range (D.d 1 0).hom) + finrank F (LinearMap.range (D.d 0 1).hom) =
      finrank F (LinearMap.range (C.d 1 0).hom) + finrank F (LinearMap.range (C.d 0 1).hom)) :
    D.Acyclic ↔ C.Acyclic := by
  have : ∀ i, Module.Finite F (C.X i) := fun i ↦ .of_basis (c i)
  have : ∀ i, Module.Finite F (D.X i) := fun i ↦ .of_basis (e i)
  have hX (i) : finrank F (D.X i) = finrank F (C.X i) :=
    (finrank_eq_card_basis (e i)).trans (finrank_eq_card_basis (c i)).symm
  have h₀ : D.ExactAt 0 ↔ C.ExactAt 0 :=
    exactAt_iff_of_finrank_range_add_eq prev_zmod_two_zero next_zmod_two_zero (hX 0) hd
  have h₁ : D.ExactAt 1 ↔ C.ExactAt 1 :=
    exactAt_iff_of_finrank_range_add_eq prev_zmod_two_one next_zmod_two_one (hX 1) (by omega)
  refine forall_congr' fun j ↦ ?_
  fin_cases j
  exacts [h₀, h₁]

end Acyclic

section BasisChange

variable (c' : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The basis-change formula for the torsion: replacing the bases `c i` of `C` by `c' i`
multiplies the torsion by `[c'₀ / c₀] · [c'₁ / c₁]⁻¹`, where `[c'ᵢ / cᵢ]` is the determinant of
`c' i` with respect to `c i`. This holds for every complex, both sides being `0` when `C` is not
acyclic. -/
theorem parityTorsion_eq_mul_det :
    C.parityTorsion c' = C.parityTorsion c * ((c 0).det (c' 0) * ((c 1).det (c' 1))⁻¹) := by
  by_cases h : C.Acyclic
  swap
  · simp [parityTorsion_of_not_acyclic _ _ h]
  -- Compute both torsions with the same boundary bases and lifts.
  rw [parityTorsion_eq (c := c) h (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1)
      (chosenBoundaryLift C c 0 1) (chosenBoundaryLift_spec C c 0 1)
      (chosenBoundaryLift C c 1 0) (chosenBoundaryLift_spec C c 1 0),
    parityTorsion_eq (c := c') h (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1)
      (chosenBoundaryLift C c 0 1) (chosenBoundaryLift_spec C c 0 1)
      (chosenBoundaryLift C c 1 0) (chosenBoundaryLift_spec C c 1 0),
    torsionBracket_eq_det_mul c _ _ _ _ _ _ _ c',
    torsionBracket_eq_det_mul c _ _ _ _ _ _ _ c']
  have hinv (i : ZMod 2) : (c' i).det (c i) = ((c i).det (c' i))⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by rw [Basis.det_mul_det, Basis.det_self]
  rw [hinv, hinv, mul_inv, inv_inv]
  ring

/-- Reordering the bases `c i` of `C` by permutations `σ i` multiplies the torsion by the product
of the signs of `σ 0` and `σ 1`. -/
theorem parityTorsion_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.parityTorsion (fun i ↦ (c i).reindex (σ i)) =
      C.parityTorsion c *
        (((Equiv.Perm.sign (σ 0) : ℤ) : F) * ((Equiv.Perm.sign (σ 1) : ℤ) : F)) := by
  rw [parityTorsion_eq_mul_det c, Basis.det_reindex_self, Basis.det_reindex_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ 1)) with hσ | hσ <;> simp [hσ]

/-- The torsion in the bases `c i` is the torsion in the bases reordered by permutations `σ i`,
times the product of the signs of `σ 0` and `σ 1`. -/
theorem parityTorsion_eq_reindex_mul (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.parityTorsion c =
      C.parityTorsion (fun i ↦ (c i).reindex (σ i)) *
        (((Equiv.Perm.sign (σ 0) : ℤ) : F) * ((Equiv.Perm.sign (σ 1) : ℤ) : F)) := by
  have hc : (fun i ↦ ((c i).reindex (σ i)).reindex (σ i).symm) = c :=
    funext fun i ↦ Basis.eq_of_apply_eq fun x ↦ by simp
  simpa only [hc, Equiv.Perm.sign_symm] using
    parityTorsion_reindex (fun i ↦ (c i).reindex (σ i)) fun i ↦ (σ i).symm

/-- Rescaling the vectors of the bases `c i` of `C` by units `w i l` multiplies the torsion by
`(∏ₗ w 0 l) · (∏ₗ w 1 l)⁻¹`. -/
theorem parityTorsion_unitsSMul (w : ∀ i, Fin (n i) → Fˣ) :
    C.parityTorsion (fun i ↦ (c i).unitsSMul (w i)) =
      C.parityTorsion c * ((∏ l, (w 0 l : F)) * (∏ l, (w 1 l : F))⁻¹) := by
  rw [parityTorsion_eq_mul_det c]
  simp

end BasisChange

section ScalarExtension

/-! ### Scalar extension along a homomorphism of fields -/

variable {c} {K : Type*} [Field K] (φ : F →+* K)
  {D : HomologicalComplex (ModuleCat K) (ComplexShape.up (ZMod 2))}
  {e : ∀ i, Basis (Fin (n i)) K (D.X i)}

/-- **Scalar extension of the torsion.** Let `φ : F →+* K` be a homomorphism of fields, and let
`D` be a two-periodic complex of vector spaces over `K` with bases `e i` in which the matrices of
the differentials are the images under `φ` of the matrices of the differentials of `C` in the bases
`c i`; that is, `(D, e)` is the scalar extension of `(C, c)` along `φ`. Then the torsion of `D` is
the image under `φ` of the torsion of `C`. This holds for every complex: `D` is acyclic exactly when
`C` is, and both torsions are `0` otherwise. -/
theorem map_parityTorsion
    (hd : ∀ i j, LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) :
    φ (C.parityTorsion c) = D.parityTorsion e := by
  have hDC : D.Acyclic ↔ C.Acyclic := acyclic_iff_of_toMatrix_eq φ fun i j _ ↦ hd i j
  by_cases h : C.Acyclic
  swap
  · rw [parityTorsion_of_not_acyclic C c h, parityTorsion_of_not_acyclic D e (mt hDC.1 h),
      map_zero]
  have hD := hDC.2 h
  -- Compute the torsion of `D` with the images of the chosen boundary bases and lifts of `C` under
  -- the `φ`-semilinear maps `semilinearMap φ (c i) (e i)`; each bracket is then the image of the
  -- corresponding bracket of `C`.
  let b (i j : ZMod 2) := boundaryBasisSemilinearMap φ (hd i j) (chosenBoundaryBasis C c i j)
  have hs (i j : ZMod 2) (l) :
      (D.d i j).hom ((c i).semilinearMap φ (e i) (chosenBoundaryLift C c i j l)) = b i j l := by
    rw [coe_boundaryBasisSemilinearMap, LinearMap.toMatrix_eq_map_toMatrix_iff.1 (hd i j),
      chosenBoundaryLift_spec]
  rw [parityTorsion_eq h (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1) _
      (chosenBoundaryLift_spec C c 0 1) _ (chosenBoundaryLift_spec C c 1 0),
    parityTorsion_eq hD (b 1 0) (b 0 1) ((c 0).semilinearMap φ (e 0) ∘ chosenBoundaryLift C c 0 1)
      (hs 0 1) ((c 1).semilinearMap φ (e 1) ∘ chosenBoundaryLift C c 1 0) (hs 1 0),
    torsionBracket_semilinearMap φ _ _ (h 1) (hD 1) _ _ _ _ _ _
      (coe_boundaryBasisSemilinearMap φ (hd 0 1) _) (hs 1 0),
    torsionBracket_semilinearMap φ _ _ (h 0) (hD 0) _ _ _ _ _ _
      (coe_boundaryBasisSemilinearMap φ (hd 1 0) _) (hs 0 1), map_mul, map_inv₀]

end ScalarExtension

section TwoTerm

include c in
private theorem eq_zero_of_dim_eq_zero {i : ZMod 2} (hi : n i = 0) (x : C.X i) : x = 0 := by
  have : IsEmpty (Fin (n i)) := by rw [hi]; infer_instance
  exact (c i).repr.injective (Subsingleton.elim _ _)

/-- A basis of the zero subspace, the boundaries of a vanishing differential. -/
private def rangeBasisOfEqZero {i i' : ZMod 2} (hd : C.d i i' = 0) :
    Basis (Fin 0) F (LinearMap.range (C.d i i').hom) :=
  haveI : Subsingleton (LinearMap.range (C.d i i').hom) := by
    rw [hd, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance
  Basis.empty _

/-- When the differential `C.d i i'` is injective, the images of the basis `c i` form a basis of
its range. -/
private def rangeBasisOfInjective {i i' : ZMod 2} (hd : Function.Injective (C.d i i').hom) :
    Basis (Fin (n i)) F (LinearMap.range (C.d i i').hom) :=
  (c i).map (LinearEquiv.ofInjective _ hd)

@[simp]
private theorem coe_rangeBasisOfInjective {i i' : ZMod 2} (hd : Function.Injective (C.d i i').hom)
    (l : Fin (n i)) : (rangeBasisOfInjective c hd l : C.X i') = (C.d i i').hom (c i l) := by
  simp [rangeBasisOfInjective]

variable {c} in
/-- The torsion of an acyclic complex with one vanishing differential `C.d i i'`, when the other
differential `C.d i' i` is injective: it is the quotient of the determinants, in the bases `c`, of
the images of `c i'` by `C.d i' i` and of `c i'` itself, placed according to the parity of `i'`.
-/
private theorem parityTorsion_of_d_eq_zero_of_injective {i i' : ZMod 2} (hii' : i + 1 = i')
    (h : C.Acyclic) (hd : C.d i i' = 0) (hinj : Function.Injective (C.d i' i).hom)
    (hn : n i = n i') :
    torsionBracket c ((ComplexShape.up _).prev_eq' hii')
        ((ComplexShape.up _).next_eq' (hii' ▸ CharTwo.add_cancel_right i 1)) (h i')
        (rangeBasisOfEqZero hd) (rangeBasisOfInjective c hinj) (c i') (fun l ↦ by simp) = 1 ∧
      torsionBracket c ((ComplexShape.up _).prev_eq' (hii' ▸ CharTwo.add_cancel_right i 1))
          ((ComplexShape.up _).next_eq' hii') (h i) (rangeBasisOfInjective c hinj)
          (rangeBasisOfEqZero hd) Fin.elim0 (fun l ↦ l.elim0) =
        (c i).det fun l ↦ (C.d i' i).hom (c i' (Fin.cast hn l)) := by
  constructor
  · rw [torsionBracket_eq_det_right _ _ _ _ _ _ _ _ (by simp)]
    simp [Basis.det_self]
  · rw [torsionBracket_eq_det_left _ _ _ _ _ _ _ _ hn]
    simp

variable {c} in
/-- If the family of images of the basis `c i'` under `C.d i' i` has nonzero determinant with
respect to `c i`, and `C.d i i' = 0`, the complex is acyclic. -/
private theorem acyclic_of_det_ne_zero {i i' : ZMod 2} (hii' : i + 1 = i') (hd : C.d i i' = 0)
    (hn : n i = n i') (hdet : (c i).det (fun l ↦ (C.d i' i).hom (c i' (Fin.cast hn l))) ≠ 0) :
    C.Acyclic := by
  -- The images of `c i'` form a basis of `C i`, so `C.d i' i` is bijective.
  have hb := (c i).is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet)
  have hsurj : Function.Surjective (C.d i' i).hom := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hb.2, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact ⟨_, rfl⟩
  have hinj : Function.Injective (C.d i' i).hom := by
    let _ : Module.Finite F (C.X i) := .of_basis (c i)
    let _ : Module.Finite F (C.X i') := .of_basis (c i')
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_eq_card_basis (c i), finrank_eq_card_basis (c i'), Fintype.card_fin,
        Fintype.card_fin, hn])).2 hsurj
  exact (C.acyclic_iff_bijective_of_d_eq_zero hii' hd).2 ⟨hinj, hsurj⟩

variable {c} in
/-- The torsion of a two-periodic complex whose even-to-odd differential `d₀` vanishes and whose two
spaces have the same dimension is the inverse of the determinant of the odd-to-even differential
`d₁` in the bases `c`. Both sides vanish when `C` is not acyclic, that is when `d₁` is not
invertible. For instance multiplication by `a` on `F` from the odd to the even degree has torsion
`a⁻¹`. -/
theorem parityTorsion_of_d_zero_one (hd : C.d 0 1 = 0) (hn : n 0 = n 1) :
    C.parityTorsion c = ((c 0).det fun l ↦ (C.d 1 0).hom (c 1 (Fin.cast hn l)))⁻¹ := by
  by_cases h : C.Acyclic
  · have hinj := ((C.acyclic_iff_bijective_of_d_eq_zero (zero_add 1) hd).1 h).1
    obtain ⟨h₁, h₀⟩ := parityTorsion_of_d_eq_zero_of_injective (c := c) (zero_add 1) h hd hinj hn
    rw [parityTorsion_eq h (rangeBasisOfInjective c hinj) (rangeBasisOfEqZero hd) Fin.elim0
      (fun l ↦ l.elim0) (c 1) (fun l ↦ by simp), h₁, h₀, one_mul]
  · rw [parityTorsion_of_not_acyclic C c h, eq_comm, inv_eq_zero]
    by_contra hdet
    exact h (acyclic_of_det_ne_zero (zero_add 1) hd hn hdet)

variable {c} in
/-- The torsion of a two-periodic complex whose odd-to-even differential `d₁` vanishes and whose two
spaces have the same dimension is the determinant of the even-to-odd differential `d₀` in the
bases `c`. Both sides vanish when `C` is not acyclic, that is when `d₀` is not invertible. -/
theorem parityTorsion_of_d_one_zero (hd : C.d 1 0 = 0) (hn : n 1 = n 0) :
    C.parityTorsion c = (c 1).det fun l ↦ (C.d 0 1).hom (c 0 (Fin.cast hn l)) := by
  by_cases h : C.Acyclic
  · have hinj := ((C.acyclic_iff_bijective_of_d_eq_zero (by decide) hd).1 h).1
    obtain ⟨h₀, h₁⟩ := parityTorsion_of_d_eq_zero_of_injective (c := c) (by decide) h hd hinj hn
    rw [parityTorsion_eq h (rangeBasisOfEqZero hd) (rangeBasisOfInjective c hinj) (c 0)
      (fun l ↦ by simp) Fin.elim0 (fun l ↦ l.elim0), h₀, h₁, inv_one, mul_one]
  · rw [parityTorsion_of_not_acyclic C c h, eq_comm]
    by_contra hdet
    exact h (acyclic_of_det_ne_zero (by decide) hd hn hdet)

variable {c} in
/-- The zero two-periodic complex, with the empty bases, has torsion `1`. -/
theorem parityTorsion_eq_one (h₀ : n 0 = 0) (h₁ : n 1 = 0) : C.parityTorsion c = 1 := by
  have hd : C.d 1 0 = 0 := by
    ext x
    exact eq_zero_of_dim_eq_zero c h₀ _
  have : IsEmpty (Fin (n 1)) := by rw [h₁]; infer_instance
  rw [parityTorsion_of_d_one_zero hd (h₁.trans h₀.symm)]
  simp [Basis.det_isEmpty]

end TwoTerm

section Transport

/-! ### Transport along linear equivalences -/

variable {c} {D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))} {m : ZMod 2 → ℕ}
  {d : ∀ i, Basis (Fin (m i)) F (D.X i)}

/-- The basis of the boundaries of `D` in degree `j'` transported along `e_j` from a basis `b` of
the boundaries of `C` in degree `j`. -/
private def mapRangeBasis {j k j' k' : ZMod 2} (eⱼ : C.X j ≃ₗ[F] D.X j')
    (eₖ : C.X k ≃ₗ[F] D.X k') {u : F} (hu : u ≠ 0)
    (h : ∀ x, (D.d k' j').hom (eₖ x) = u • eⱼ ((C.d k j).hom x)) {p : ℕ}
    (b : Basis (Fin p) F (LinearMap.range (C.d k j).hom)) :
    Basis (Fin p) F (LinearMap.range (D.d k' j').hom) :=
  b.map (boundaryEquivOfLinearEquiv eⱼ eₖ hu.isUnit h)

private theorem coe_mapRangeBasis {j k j' k' : ZMod 2} (eⱼ : C.X j ≃ₗ[F] D.X j')
    (eₖ : C.X k ≃ₗ[F] D.X k') {u : F} (hu : u ≠ 0)
    (h : ∀ x, (D.d k' j').hom (eₖ x) = u • eⱼ ((C.d k j).hom x)) {p : ℕ}
    (b : Basis (Fin p) F (LinearMap.range (C.d k j).hom)) (l : Fin p) :
    (mapRangeBasis eⱼ eₖ hu h b l : D.X j') = eⱼ (b l) := by
  simp [mapRangeBasis]

/-- Rescaled by `u⁻¹`, the images under `e_j` of lifts through the differential of `C` of a
basis `b` of its boundaries are lifts through the differential of `D` of the transported basis. -/
private theorem d_inv_smul_apply {j k j' k' : ZMod 2} (eⱼ : C.X j ≃ₗ[F] D.X j')
    (eₖ : C.X k ≃ₗ[F] D.X k') {u : F} (hu : u ≠ 0)
    (h : ∀ x, (D.d j' k').hom (eⱼ x) = u • eₖ ((C.d j k).hom x)) {q : ℕ}
    {b : Basis (Fin q) F (LinearMap.range (C.d j k).hom)} {s : Fin q → C.X j}
    (hs : ∀ l, (C.d j k).hom (s l) = b l) (l : Fin q) :
    (D.d j' k').hom (u⁻¹ • eⱼ (s l)) = mapRangeBasis eₖ eⱼ hu h b l := by
  rw [coe_mapRangeBasis, map_smul, h, smul_smul, inv_mul_cancel₀ hu, one_smul, hs]

/-- **Transport of the torsion along linear equivalences.** Let `e₀ : C₀ ≃ D₀` and `e₁ : C₁ ≃ D₁`
be linear equivalences intertwining the differentials of `C` and `D` up to a nonzero scalar `u`,
`D.d ∘ e = u • (e ∘ C.d)`, and let the bases `d i` of `D` be the images of the bases `c i` of `C`.
Then `τ(D, d) = τ(C, c) · u ^ q / u ^ p`, where `p` and `q` are the ranks of the differentials
`d₁ : C₁ → C₀` and `d₀ : C₀ → C₁`. This holds for every complex, both sides being `0` when `C` is
not acyclic. -/
theorem parityTorsion_eq_mul_of_linearEquiv (e₀ : C.X 0 ≃ₗ[F] D.X 0) (e₁ : C.X 1 ≃ₗ[F] D.X 1)
    {u : F} (hu : u ≠ 0) (h₀₁ : ∀ x, (D.d 0 1).hom (e₀ x) = u • e₁ ((C.d 0 1).hom x))
    (h₁₀ : ∀ x, (D.d 1 0).hom (e₁ x) = u • e₀ ((C.d 1 0).hom x)) (hm₀ : m 0 = n 0)
    (hm₁ : m 1 = n 1) (hd₀ : ∀ l, d 0 l = e₀ (c 0 (Fin.cast hm₀ l)))
    (hd₁ : ∀ l, d 1 l = e₁ (c 1 (Fin.cast hm₁ l))) :
    D.parityTorsion d = C.parityTorsion c *
      (u ^ finrank F (LinearMap.range (C.d 0 1).hom) /
        u ^ finrank F (LinearMap.range (C.d 1 0).hom)) := by
  have hDC := acyclic_iff_of_linearEquiv_zmod_two (zero_add 1) e₀ e₁ hu.isUnit h₀₁ h₁₀
  by_cases hC : C.Acyclic
  swap
  · rw [parityTorsion_of_not_acyclic C c hC, parityTorsion_of_not_acyclic D d (mt hDC.1 hC),
      zero_mul]
  have hD := hDC.2 hC
  -- Transport the chosen boundary bases of `C` along `e`, and its lifts rescaled by `u⁻¹`.
  set b₀ := chosenBoundaryBasis C c 1 0
  set b₁ := chosenBoundaryBasis C c 0 1
  set s₀ := chosenBoundaryLift C c 0 1
  set s₁ := chosenBoundaryLift C c 1 0
  have hs₀ := d_inv_smul_apply e₀ e₁ hu h₀₁ (chosenBoundaryLift_spec C c 0 1)
  have hs₁ := d_inv_smul_apply e₁ e₀ hu h₁₀ (chosenBoundaryLift_spec C c 1 0)
  rw [parityTorsion_eq hC b₀ b₁ s₀ (chosenBoundaryLift_spec C c 0 1) s₁
      (chosenBoundaryLift_spec C c 1 0),
    parityTorsion_eq hD _ _ _ hs₀ _ hs₁,
    torsionBracket_eq_pow_mul c prev_zmod_two_one next_zmod_two_one (hC 1) b₁ b₀ s₁
      (chosenBoundaryLift_spec C c 1 0) prev_zmod_two_one next_zmod_two_one (hD 1) _ _ _ hs₁
      e₁ hm₁ hd₁ (coe_mapRangeBasis e₁ e₀ hu h₀₁ b₁) u⁻¹ fun _ ↦ rfl,
    torsionBracket_eq_pow_mul c prev_zmod_two_zero next_zmod_two_zero (hC 0) b₀ b₁ s₀
      (chosenBoundaryLift_spec C c 0 1) prev_zmod_two_zero next_zmod_two_zero (hD 0) _ _ _ hs₀
      e₀ hm₀ hd₀ (coe_mapRangeBasis e₀ e₁ hu h₁₀ b₀) u⁻¹ fun _ ↦ rfl]
  have := torsionBracket_ne_zero c prev_zmod_two_zero next_zmod_two_zero (hC 0) b₀ b₁ s₀
    (chosenBoundaryLift_spec C c 0 1)
  simp only [inv_pow]
  field_simp

/-- **Transport of the torsion along parity-reversing linear equivalences.** Let
`e₀ : C₁ ≃ D₀` and `e₁ : C₀ ≃ D₁` be linear equivalences exchanging the parities and intertwining
the differentials of `C` and `D` up to a nonzero scalar `u`, `D.d ∘ e = u • (e ∘ C.d)`, and let the
bases `d 0` and `d 1` of `D` be the images of the bases `c 1` and `c 0` of `C`. Then
`τ(D, d) = τ(C, c)⁻¹ · u ^ p / u ^ q`, where `p` and `q` are the ranks of the differentials
`d₁ : C₁ → C₀` and `d₀ : C₀ → C₁`. This holds for every complex, both sides being `0` when `C` is
not acyclic. -/
theorem parityTorsion_eq_inv_mul_of_linearEquiv (e₀ : C.X 1 ≃ₗ[F] D.X 0)
    (e₁ : C.X 0 ≃ₗ[F] D.X 1) {u : F} (hu : u ≠ 0)
    (h₀₁ : ∀ x, (D.d 0 1).hom (e₀ x) = u • e₁ ((C.d 1 0).hom x))
    (h₁₀ : ∀ x, (D.d 1 0).hom (e₁ x) = u • e₀ ((C.d 0 1).hom x)) (hm₀ : m 0 = n 1)
    (hm₁ : m 1 = n 0) (hd₀ : ∀ l, d 0 l = e₀ (c 1 (Fin.cast hm₀ l)))
    (hd₁ : ∀ l, d 1 l = e₁ (c 0 (Fin.cast hm₁ l))) :
    D.parityTorsion d = (C.parityTorsion c)⁻¹ *
      (u ^ finrank F (LinearMap.range (C.d 1 0).hom) /
        u ^ finrank F (LinearMap.range (C.d 0 1).hom)) := by
  have hDC :=
    acyclic_iff_of_linearEquiv_zmod_two (CharTwo.add_self_eq_zero 1) e₀ e₁ hu.isUnit h₀₁ h₁₀
  by_cases hC : C.Acyclic
  swap
  · rw [parityTorsion_of_not_acyclic C c hC, parityTorsion_of_not_acyclic D d (mt hDC.1 hC),
      inv_zero, zero_mul]
  have hD := hDC.2 hC
  -- Transport the chosen boundary bases of `C` along `e`, and its lifts rescaled by `u⁻¹`; the
  -- boundaries of `D` in degree `0` come from those of `C` in degree `1`, and conversely.
  set b₀ := chosenBoundaryBasis C c 1 0
  set b₁ := chosenBoundaryBasis C c 0 1
  set s₀ := chosenBoundaryLift C c 0 1
  set s₁ := chosenBoundaryLift C c 1 0
  have hs₀ := d_inv_smul_apply e₀ e₁ hu h₀₁ (chosenBoundaryLift_spec C c 1 0)
  have hs₁ := d_inv_smul_apply e₁ e₀ hu h₁₀ (chosenBoundaryLift_spec C c 0 1)
  rw [parityTorsion_eq hC b₀ b₁ s₀ (chosenBoundaryLift_spec C c 0 1) s₁
      (chosenBoundaryLift_spec C c 1 0),
    parityTorsion_eq hD _ _ _ hs₀ _ hs₁,
    torsionBracket_eq_pow_mul c prev_zmod_two_zero next_zmod_two_zero (hC 0) b₀ b₁ s₀
      (chosenBoundaryLift_spec C c 0 1) prev_zmod_two_one next_zmod_two_one (hD 1) _ _ _ hs₁
      e₁ hm₁ hd₁ (coe_mapRangeBasis e₁ e₀ hu h₀₁ b₀) u⁻¹ fun _ ↦ rfl,
    torsionBracket_eq_pow_mul c prev_zmod_two_one next_zmod_two_one (hC 1) b₁ b₀ s₁
      (chosenBoundaryLift_spec C c 1 0) prev_zmod_two_zero next_zmod_two_zero (hD 0) _ _ _ hs₀
      e₀ hm₀ hd₀ (coe_mapRangeBasis e₀ e₁ hu h₁₀ b₁) u⁻¹ fun _ ↦ rfl]
  have := torsionBracket_ne_zero c prev_zmod_two_one next_zmod_two_one (hC 1) b₁ b₀ s₁
    (chosenBoundaryLift_spec C c 1 0)
  simp only [inv_pow, mul_inv]
  field_simp

end Transport

section Iso

variable {D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))} (e : C ≅ D)

/-- The torsion is invariant under isomorphisms of based two-periodic complexes: transporting the
bases `c i` of `C` along an isomorphism `e : C ≅ D` gives bases of `D` for which `D` has the same
torsion as `C`. -/
theorem parityTorsion_map :
    D.parityTorsion (fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv) = C.parityTorsion c := by
  rw [parityTorsion_eq_mul_of_linearEquiv (c := c) (Hom.isoApp e 0).toLinearEquiv
    (Hom.isoApp e 1).toLinearEquiv one_ne_zero (fun x ↦ ?_) (fun x ↦ ?_) rfl rfl (fun l ↦ ?_)
    (fun l ↦ ?_)]
  · simp
  all_goals simp [Hom.comm_apply]

/-- The torsion under an isomorphism `e : C ≅ D` of two-periodic complexes with bases `c i` and
`c' i`: if `Aᵢ` is the matrix of `eᵢ : Cᵢ → Dᵢ` in the bases `c i` and `c' i`, then
`τ(C, c) = τ(D, c') · det (A₀) · det (A₁)⁻¹`. -/
theorem parityTorsion_eq_mul_det_toMatrix (c' : ∀ i, Basis (Fin (n i)) F (D.X i)) :
    C.parityTorsion c = D.parityTorsion c' *
      ((LinearMap.toMatrix (c 0) (c' 0) (e.hom.f 0).hom).det *
        ((LinearMap.toMatrix (c 1) (c' 1) (e.hom.f 1).hom).det)⁻¹) := by
  rw [← parityTorsion_map c e,
    parityTorsion_eq_mul_det c' fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv,
    Basis.det_apply, Basis.det_apply]
  congr 5 <;> ext k <;> simp

end Iso

section Shift

/-! ### The parity shift -/

variable (C) in
/-- The identifications of the terms of the shift `C⟦k⟧` with those of `C` intertwine the
differentials up to the sign `(-1) ^ k`. -/
private theorem shift_d_apply (k : ℤ) {i j i' j' : ZMod 2} (hi : i' = i + k) (hj : j' = j + k)
    (x : C.X i') :
    ((C⟦k⟧).d i j).hom ((C.XIsoOfEq hi).toLinearEquiv x) =
      ((k.negOnePow : ℤ) : F) • (C.XIsoOfEq hj).toLinearEquiv ((C.d i' j').hom x) := by
  have h := congr(($(TauCeti.PeriodicComplex.XIsoOfEq_hom_comp_shiftFunctor_obj_d C k hi hj)).hom x)
  rw [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul F] at h
  exact h

/-- The basis `c b` is the image of `c a` under the identification `Cₐ ≅ C_b` for `a = b`. -/
private theorem apply_eq_XIsoOfEq {a b : ZMod 2} (h : a = b) (hn : n b = n a) (l : Fin (n b)) :
    c b l = (C.XIsoOfEq h).toLinearEquiv (c a (Fin.cast hn l)) := by
  subst h
  simp

/-- **The torsion of an even shift.** Shifting a based two-periodic complex by an even integer `k`,
with the bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change its torsion. -/
theorem parityTorsion_shift_of_even {k : ℤ} (hk : Even k) :
    (C⟦k⟧).parityTorsion (fun i ↦ c (i + k)) = C.parityTorsion c := by
  have hk' : (k : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 hk
  have h₀ : (0 : ZMod 2) = 0 + k := by rw [hk', add_zero]
  have h₁ : (1 : ZMod 2) = 1 + k := by rw [hk', add_zero]
  rw [parityTorsion_eq_mul_of_linearEquiv (D := C⟦k⟧) (m := fun i ↦ n (i + k))
    (C.XIsoOfEq h₀).toLinearEquiv (C.XIsoOfEq h₁).toLinearEquiv (by simp) (shift_d_apply C k h₀ h₁)
    (shift_d_apply C k h₁ h₀) (congrArg n h₀.symm) (congrArg n h₁.symm)
    (apply_eq_XIsoOfEq c h₀ _) (apply_eq_XIsoOfEq c h₁ _), Int.negOnePow_even k hk]
  simp

/-- **The parity shift formula.** Shifting a based two-periodic complex by an odd integer `k`, for
instance by `1`, exchanges its even and odd terms, `C⟦k⟧ᵢ = Cᵢ₊ₖ` with the bases `c (i + k)`, and
negates its differentials; its torsion becomes `(-1) ^ n₀ · τ(C, c)⁻¹`, where `n₀` is the dimension
of `C₀`. Both sides are `0` when `C` is not acyclic. -/
theorem parityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) :
    (C⟦k⟧).parityTorsion (fun i ↦ c (i + k)) = (-1) ^ n 0 * (C.parityTorsion c)⁻¹ := by
  have hk' : (k : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hk
  have h₀ : (1 : ZMod 2) = 0 + k := by rw [hk', zero_add]
  have h₁ : (0 : ZMod 2) = 1 + k := by rw [hk', CharTwo.add_self_eq_zero]
  rw [parityTorsion_eq_inv_mul_of_linearEquiv (D := C⟦k⟧) (m := fun i ↦ n (i + k))
    (C.XIsoOfEq h₀).toLinearEquiv (C.XIsoOfEq h₁).toLinearEquiv (by simp) (shift_d_apply C k h₀ h₁)
    (shift_d_apply C k h₁ h₀) (congrArg n h₀.symm) (congrArg n h₁.symm)
    (apply_eq_XIsoOfEq c h₀ _) (apply_eq_XIsoOfEq c h₁ _), Int.negOnePow_odd k hk]
  by_cases hC : C.Acyclic
  swap
  · simp [parityTorsion_of_not_acyclic C c hC]
  -- For an acyclic complex `n₀ = p + q`, the sum of the ranks of the two differentials.
  rw [eq_add_of_exactAt c prev_zmod_two_zero next_zmod_two_zero (hC 0)
    (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1)]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, div_eq_mul_inv, ← inv_pow,
    inv_neg, inv_one]
  ring

end Shift

section ShortExact

/-! ### Multiplicativity in short exact sequences -/

variable {S : ShortComplex (HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2)))}
  {n₁ n₃ : ZMod 2 → ℕ}

/-- **Multiplicativity of the torsion.** Let `0 → C₁ → C₂ → C₃ → 0` be a short exact sequence of
two-periodic complexes of vector spaces, with `C₁` and `C₃` acyclic, and with compatible bases: the
basis `c₂ i` of `C₂ᵢ` is the image of the basis `c₁ i` of `C₁ᵢ` followed by lifts of the basis
`c₃ i` of `C₃ᵢ`. Then `τ(C₂) = ε · τ(C₁) · τ(C₃)`, with the sign
`ε = (-1) ^ (dim B₃,₁ · dim B₁,₀ + dim B₃,₀ · dim B₁,₁)` given by the dimensions of the boundaries
`Bₖ,ᵢ ⊆ Cₖ,ᵢ`, the images of the differentials into degree `i`. -/
theorem parityTorsion_eq_mul_of_shortExact (hS : S.ShortExact) (h₁ : S.X₁.Acyclic)
    (h₃ : S.X₃.Acyclic) (c₁ : ∀ i, Basis (Fin (n₁ i)) F (S.X₁.X i))
    (c₃ : ∀ i, Basis (Fin (n₃ i)) F (S.X₃.X i)) (c₂ : ∀ i, Basis (Fin (n₁ i + n₃ i)) F (S.X₂.X i))
    (hc₁ : ∀ i k, c₂ i (Fin.castAdd (n₃ i) k) = (S.f.f i).hom (c₁ i k))
    (hc₃ : ∀ i k, (S.g.f i).hom (c₂ i (Fin.natAdd (n₁ i) k)) = c₃ i k) :
    S.X₂.parityTorsion c₂ =
      (-1) ^ (finrank F (LinearMap.range (S.X₃.d 0 1).hom) *
          finrank F (LinearMap.range (S.X₁.d 1 0).hom) +
        finrank F (LinearMap.range (S.X₃.d 1 0).hom) *
          finrank F (LinearMap.range (S.X₁.d 0 1).hom)) *
      (S.X₁.parityTorsion c₁ * S.X₃.parityTorsion c₃) := by
  have hf := hS.moduleCat_injective_f_f
  have hfg := hS.moduleCat_exact_f_f
  have hg := hS.moduleCat_surjective_g_f
  -- Give the boundaries of `C₂` into degree `j` the basis made of the chosen boundary basis of `C₁`
  -- followed by the boundaries of lifts `t i j` of the chosen lifts of `C₃` from degree `i`.
  let t := shortExactBoundaryLift hg c₃
  have ht := shortExactBoundaryLift_spec hg c₃
  let β (i j : ZMod 2) (hij : (ComplexShape.up (ZMod 2)).next i = j) :=
    shortExactBoundaryBasis hf hfg hg hij (h₃ i) (chosenBoundaryBasis S.X₁ c₁ i j)
      (chosenBoundaryBasis S.X₃ c₃ i j) (t i j) (ht i j)
  let s (i j : ZMod 2) :=
    Fin.append (fun k ↦ (S.f.f i).hom (chosenBoundaryLift S.X₁ c₁ i j k)) (t i j)
  have hs (i j : ZMod 2) (hij) : ∀ k, (S.X₂.d i j).hom (s i j k) = β i j hij k :=
    d_append_shortExactBoundaryBasis hf hfg hg hij (h₃ i) _ _ _ (ht i j) _
      (chosenBoundaryLift_spec S.X₁ c₁ i j)
  rw [parityTorsion_eq (hS.acyclic_X₂ h₁ h₃) (β 1 0 next_zmod_two_one) (β 0 1 next_zmod_two_zero)
      (s 0 1) (hs 0 1 _) (s 1 0) (hs 1 0 _),
    parityTorsion_eq h₁ (chosenBoundaryBasis S.X₁ c₁ 1 0) (chosenBoundaryBasis S.X₁ c₁ 0 1)
      (chosenBoundaryLift S.X₁ c₁ 0 1) (chosenBoundaryLift_spec S.X₁ c₁ 0 1)
      (chosenBoundaryLift S.X₁ c₁ 1 0) (chosenBoundaryLift_spec S.X₁ c₁ 1 0),
    parityTorsion_eq h₃ (chosenBoundaryBasis S.X₃ c₃ 1 0) (chosenBoundaryBasis S.X₃ c₃ 0 1)
      (fun k ↦ (S.g.f 0).hom (t 0 1 k)) (ht 0 1) (fun k ↦ (S.g.f 1).hom (t 1 0 k)) (ht 1 0),
    torsionBracket_shortExactBoundaryBasis hf hfg hg hc₁ hc₃ prev_zmod_two_one next_zmod_two_one
      next_zmod_two_zero _ (h₁ 1) (h₃ 0) (h₃ 1) _ _ _ (ht 0 1) _ _ _ (ht 1 0) _
      (chosenBoundaryLift_spec S.X₁ c₁ 1 0),
    torsionBracket_shortExactBoundaryBasis hf hfg hg hc₁ hc₃ prev_zmod_two_zero next_zmod_two_zero
      next_zmod_two_one _ (h₁ 0) (h₃ 1) (h₃ 0) _ _ _ (ht 1 0) _ _ _ (ht 0 1) _
      (chosenBoundaryLift_spec S.X₁ c₁ 0 1)]
  -- The two signs are `±1`, so the sign of the even bracket is its own inverse.
  simp only [mul_inv, pow_add, ← inv_pow, inv_neg, inv_one]
  ring

/-- **Torsion of a split short exact sequence.** Let `0 → C₁ → C₂ → C₃ → 0` be a split short exact
sequence of two-periodic complexes of vector spaces, with compatible bases: the basis `c₂ i` of
`C₂ᵢ` is the image of the basis `c₁ i` of `C₁ᵢ` followed by lifts of the basis `c₃ i` of `C₃ᵢ`.
Then `τ(C₂) = ε · τ(C₁) · τ(C₃)`, with the sign
`ε = (-1) ^ (dim B₃,₁ · dim B₁,₀ + dim B₃,₀ · dim B₁,₁)` given by the dimensions of the boundaries
`Bₖ,ᵢ ⊆ Cₖ,ᵢ`. This holds for all complexes: when `C₁` or `C₃` is not acyclic, neither is `C₂`,
and both sides are `0`. -/
theorem parityTorsion_eq_mul_of_splitting (σ : S.Splitting)
    (c₁ : ∀ i, Basis (Fin (n₁ i)) F (S.X₁.X i)) (c₃ : ∀ i, Basis (Fin (n₃ i)) F (S.X₃.X i))
    (c₂ : ∀ i, Basis (Fin (n₁ i + n₃ i)) F (S.X₂.X i))
    (hc₁ : ∀ i k, c₂ i (Fin.castAdd (n₃ i) k) = (S.f.f i).hom (c₁ i k))
    (hc₃ : ∀ i k, (S.g.f i).hom (c₂ i (Fin.natAdd (n₁ i) k)) = c₃ i k) :
    S.X₂.parityTorsion c₂ =
      (-1) ^ (finrank F (LinearMap.range (S.X₃.d 0 1).hom) *
          finrank F (LinearMap.range (S.X₁.d 1 0).hom) +
        finrank F (LinearMap.range (S.X₃.d 1 0).hom) *
          finrank F (LinearMap.range (S.X₁.d 0 1).hom)) *
      (S.X₁.parityTorsion c₁ * S.X₃.parityTorsion c₃) := by
  by_cases h : S.X₁.Acyclic ∧ S.X₃.Acyclic
  · exact parityTorsion_eq_mul_of_shortExact σ.shortExact h.1 h.2 c₁ c₃ c₂ hc₁ hc₃
  rw [parityTorsion_of_not_acyclic _ _ fun h₂ ↦ h ⟨σ.acyclic_X₁ h₂, σ.acyclic_X₃ h₂⟩]
  rcases not_and_or.1 h with h | h <;> simp [parityTorsion_of_not_acyclic _ _ h]

variable {C₁ C₃ : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}

/-- **Torsion of a direct sum.** The torsion of the biproduct `C₁ ⊞ C₃` of two based two-periodic
complexes, based in each degree by the basis of `C₁` followed by the basis of `C₃`, is
`τ(C₁ ⊞ C₃) = ε · τ(C₁) · τ(C₃)`, with the sign
`ε = (-1) ^ (dim B₃,₁ · dim B₁,₀ + dim B₃,₀ · dim B₁,₁)` given by the dimensions of the boundaries
`Bₖ,ᵢ ⊆ Cₖ,ᵢ`. This holds for all complexes: `C₁ ⊞ C₃` is acyclic exactly when `C₁` and `C₃` both
are, and both sides are `0` otherwise. -/
theorem parityTorsion_biprod (c₁ : ∀ i, Basis (Fin (n₁ i)) F (C₁.X i))
    (c₃ : ∀ i, Basis (Fin (n₃ i)) F (C₃.X i)) :
    (C₁ ⊞ C₃).parityTorsion (fun i ↦ (biprodXBasis (c₁ i) (c₃ i)).reindex finSumFinEquiv) =
      (-1) ^ (finrank F (LinearMap.range (C₃.d 0 1).hom) *
          finrank F (LinearMap.range (C₁.d 1 0).hom) +
        finrank F (LinearMap.range (C₃.d 1 0).hom) *
          finrank F (LinearMap.range (C₁.d 0 1).hom)) *
      (C₁.parityTorsion c₁ * C₃.parityTorsion c₃) :=
  parityTorsion_eq_mul_of_splitting (ShortComplex.Splitting.ofHasBinaryBiproduct C₁ C₃) c₁ c₃ _
    (by simp) (by simp [← ModuleCat.comp_apply])

end ShortExact

end HomologicalComplex
