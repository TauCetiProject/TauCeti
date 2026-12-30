/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Sign

/-!
# Signs of the legs of a global shtuka and the degree balance

Let `x_i : S ⟶ X` be the legs of a global shtuka `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m ≅ (Frob_S × id_X)^* E₀` for
`GL_n`, with at most one leg in each block, and let `μ_i ∈ {1, -1}`. The shtuka is _elementary of
sign_ `μ` if its modification at `x_i` is an elementary modification of sign `μ_i` along the graph
of `x_i`: the bundle grows by a line bundle on the graph for `μ_i = 1` and shrinks by one for
`μ_i = -1`. For one leg in each block these are the shtukas of type `μ` of Yun and Zhang, without
level structure. In Lafforgue's convention, in which a modification of coweight `ω` lowers the
degree by the sum of the entries of `ω`, the sign `1` is the coweight `(0, …, 0, -1)` and the sign
`-1` is `(1, 0, …, 0)`. Two-leg shtukas are the case of the signs `1` and `-1`, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/TwoLeg.lean`.

Let `X` be proper. The Frobenius twist preserves the degree of a bundle on the fibres `s × X`, so
the first and the last bundle of every shtuka have the same degree. Hence `∑ μ_i = 0` if a shtuka of
sign `μ` exists over a nonempty base (the _degree balance_). In particular the number of legs is
even, so there are no shtukas of this kind with a single leg.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fiberDegree_frobeniusTwist`: the Frobenius
  twist does not change the degree on the fibres over `S`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.fiberDegree_bundle_last`: the first and the last bundle of
  a global shtuka have the same degree;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isElementaryOfSign`: shtukas with given signs at the legs;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isElementaryOfSign.baseChange`: stability under base
  change;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isElementaryOfSign.sum_eq_zero`: the degree balance;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isEmpty_isElementaryOfSign`: there are no shtukas with
  unbalanced signs.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.2.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {ha : Nat.card k = p ^ a}

namespace FiniteLocallyFreeSheaf

/-- **The Frobenius twist preserves the degree on fibres.** For a vector bundle `E` on `S × X`, the
degree of `(Frob_S × id_X)^* E` on `s × X` is that of `E`, since `Frob_S` fixes the point `s` and
the degree does not change under extension of the ground field. -/
@[simp]
theorem fiberDegree_frobeniusTwist [QuasiCompact f] [QuasiSeparated f] {n : ℕ}
    (E : FixedRank (Limits.pullback S.hom f) n) (s : S.left) :
    FixedRank.fiberDegree (Limits.pullback.fst S.hom f) ((FixedRank.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E) s =
        FixedRank.fiberDegree (Limits.pullback.fst S.hom f) E s := by
  rw [partialFrobenius_eq_baseChangeMap,
    FixedRank.fiberDegree_pullback_of_isPullback (isPullback_baseChangeMap f _),
    qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated, iterateFrobenius_apply]

end FiniteLocallyFreeSheaf

namespace GlobalShtuka

open FiniteLocallyFreeSheaf (IsElementaryOfSign fiberDegree_frobeniusTwist)
open FiniteLocallyFreeSheaf.FixedRank (fiberDegree fiberDegree_congr)

variable {I : Type*} [Fintype I] {m : ℕ} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}

/-- **The first and the last bundle of a global shtuka have the same degree** on every fibre
`s × X`, because the last one is the Frobenius twist of the first. No condition on the
modifications is needed. -/
theorem fiberDegree_bundle_last [QuasiCompact f] [QuasiSeparated f] (E : GlobalShtuka ha c n x)
    (s : S.left) :
    fiberDegree (pullback.fst S.hom f) (E.chain.bundle (Fin.last m)) s =
      fiberDegree (pullback.fst S.hom f) (E.chain.bundle 0) s :=
  (fiberDegree_congr _ E.frobeniusIso s).symm.trans (fiberDegree_frobeniusTwist _ s)

variable (ha c n x) in
/-- The global shtukas that are **elementary of sign** `μ`: the modification at the leg `x i` is an
elementary modification of sign `μ i` along the graph of `x i`. The definition is intended for
partitions `c` with at most one leg in each block, as two legs in the same block would have to
satisfy the condition for the same modification. -/
def isElementaryOfSign (μ : I → ℤˣ) : ObjectProperty (GlobalShtuka ha c n x) :=
  (ModificationChain.isElementaryOfSign n (legsCompl c x) c (fun i ↦ graphSection (x i))
    μ).inverseImage (forget ha c n x)
deriving ObjectProperty.IsClosedUnderIsomorphisms

variable {μ : I → ℤˣ}

theorem isElementaryOfSign_iff_chain {E : GlobalShtuka ha c n x} :
    isElementaryOfSign ha c n x μ E ↔ ModificationChain.isElementaryOfSign n (legsCompl c x) c
      (fun i ↦ graphSection (x i)) μ E.chain :=
  Iff.rfl

theorem isElementaryOfSign_iff {E : GlobalShtuka ha c n x} :
    isElementaryOfSign ha c n x μ E ↔
      ∀ i, IsElementaryOfSign (graphSection (x i)) (μ i) (E.chain.modification (c i)) :=
  isElementaryOfSign_iff_chain.trans ModificationChain.isElementaryOfSign_iff

/-- **Base change** of a shtuka along `φ : S' ⟶ S` preserves the signs at the legs. -/
theorem isElementaryOfSign.baseChange [IsSeparated f] {E : GlobalShtuka ha c n x}
    (hE : isElementaryOfSign ha c n x μ E) (φ : S' ⟶ S) {x' : I → (S' ⟶ Over.mk f)}
    (hx : ∀ i, φ ≫ x i = x' i)
    (h : ∀ j, legsCompl c x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) :
    isElementaryOfSign ha c n x' μ ((GlobalShtuka.baseChange φ h).obj E) :=
  isElementaryOfSign_iff_chain.mpr
    ((isElementaryOfSign_iff_chain.mp hE).pullback_baseChangeMap φ hx h)

variable [IsProper f]

/-- **Degrees of the bundles of a shtuka with signs.** If `X` is proper and there is at most one leg
in each block, the degree of `E_j` on every fibre `s × X` is that of `E₀` plus the sum of the signs
of the legs in the blocks before `j`. -/
theorem isElementaryOfSign.fiberDegree_bundle (hc : c.Injective) {E : GlobalShtuka ha c n x}
    (hE : isElementaryOfSign ha c n x μ E) (s : S.left) (j : Fin (m + 1)) :
    fiberDegree (pullback.fst S.hom f) (E.chain.bundle j) s =
      fiberDegree (pullback.fst S.hom f) (E.chain.bundle 0) s +
        ∑ i with (c i).castSucc < j, (μ i : ℤ) :=
  (isElementaryOfSign_iff_chain.mp hE).fiberDegree_bundle (fun i ↦ graphSection_fst (x i)) hc
    (fun _ ↦ legsCompl_eq_top x) s j

/-- **Degree balance.** Let `X` be proper, `S` nonempty, and let there be at most one leg in each
block. If a global shtuka over `S` is elementary of sign `μ`, the signs `μ_i` add up to zero. -/
theorem isElementaryOfSign.sum_eq_zero [Nonempty S.left] (hc : c.Injective)
    {E : GlobalShtuka ha c n x} (hE : isElementaryOfSign ha c n x μ E) :
    ∑ i, (μ i : ℤ) = 0 := by
  obtain ⟨s⟩ := ‹Nonempty S.left›
  have h := hE.fiberDegree_bundle hc s (Fin.last m)
  rw [E.fiberDegree_bundle_last s] at h
  simpa [Fin.castSucc_lt_last] using h

/-- **There are no shtukas with unbalanced signs.** If `X` is proper, `S` is nonempty, there
is at most one leg in each block and the signs of the legs do not add up to zero, no global shtuka
over `S` has these signs. -/
theorem isEmpty_isElementaryOfSign [Nonempty S.left] (hc : c.Injective)
    (hμ : ∑ i, (μ i : ℤ) ≠ 0) : IsEmpty (isElementaryOfSign ha c n x μ).FullSubcategory :=
  ⟨fun E ↦ hμ (E.property.sum_eq_zero hc)⟩

/-- If `X` is proper and there is at most one leg in each block, a shtuka over a nonempty base with
signs at the legs has an even number of legs. -/
theorem isElementaryOfSign.even_card [Nonempty S.left] (hc : c.Injective)
    {E : GlobalShtuka ha c n x} (hE : isElementaryOfSign ha c n x μ E) :
    Even (Fintype.card I) := by
  have hμ (i : I) : ((μ i : ℤ) : ZMod 2) = 1 := by
    obtain h | h := Int.units_eq_one_or (μ i) <;> simp [h]
  simpa [hμ, ZMod.natCast_eq_zero_iff_even] using
    congrArg (Int.cast : ℤ → ZMod 2) (hE.sum_eq_zero hc)

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
