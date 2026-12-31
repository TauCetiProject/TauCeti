/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.GroupRing
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The cellular Reidemeister torsion of an abelian cover

Let `p : E → B` be the quotient covering map of a free action of a commutative group `G` on `E`
(`IsQuotientCoveringMap p G`), and let `C` be a CW complex in the Hausdorff space `B`. Choose a lift
`s n i` of each `n`-cell `i` of `C` and a numbering `e n` of the `n`-cells. The cellular chain
complex of the lift `p ⁻¹' C` is then a based chain complex over the group ring `R[G]`
(`TauCeti.cellularChainComplexGroupRing`, `TauCeti.cellularChainComplexGroupRingBasis`). For a ring
homomorphism `f : R[G] →+* Q` into a reduced Artinian ring, such as the total ring of fractions of
`ℤ[G]` for a finitely generated `G`, its **cellular Reidemeister torsion**
`TauCeti.cellularReidemeisterTorsion` is the componentwise torsion of this based complex along
`f` (`HomologicalComplex.componentwiseReidemeisterTorsion`): its component in each residue field
of `Q` is the torsion of the cellular complex with coefficients in that field. When `C` has cells
in only finitely many dimensions, a component is `0` exactly when that complex is not acyclic
(`TauCeti.mk_cellularReidemeisterTorsion_eq_zero_iff`); when `C` has cells in infinitely many
dimensions, the torsion is `0` (`TauCeti.cellularReidemeisterTorsion_of_not_finiteDimensional`).

The lifts are determined only up to the action of `G`. Translating each lift `s n i` by
`g n i ∈ G` multiplies the basis vector of the lifted cell by the deck monomial `[g n i]` of
`R[G]` (`TauCeti.cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul`), and so multiplies
the torsion by the image under `f` of the deck monomial `[∏ₙ (∏ᵢ g n i) ^ (-1) ^ n]`
(`TauCeti.cellularReidemeisterTorsion_eq_mul_of_eq_smul`): moving the lift of a `0`-cell by `g`
multiplies the torsion by `[g]`, and moving the lift of a `1`-cell by `g` multiplies it by
`[g]⁻¹`. Renumbering the cells permutes the basis vectors and changes the torsion by a sign.

So the torsion is well defined modulo signs and the images of deck monomials
(`TauCeti.TorsionClass`), whatever the lifts and numberings
(`TauCeti.mk_cellularReidemeisterTorsion_eq`). When `C` has finitely many cells in each dimension
this class is the **cellular torsion class** `TauCeti.cellularTorsionClass` of the cover, defined
with no choice of lifts or numberings (`TauCeti.mk_cellularReidemeisterTorsion`), and in particular
its zero pattern in the residue fields of `Q` does not depend on these choices
(`TauCeti.TorsionClass.map_eq_zero_iff_of_mk_eq_mk`). If `C` has cells in infinitely many
dimensions, the class is that of `0`
(`TauCeti.cellularTorsionClass_of_not_finiteDimensional`). A ring homomorphism `g : Q →+* Q'`
between reduced Artinian rings carries the torsion along `f` to the torsion along `g ∘ f`
(`TauCeti.map_cellularReidemeisterTorsion`), and so the class along `f` to the class along
`g ∘ f` (`TauCeti.map_cellularTorsionClass`); this is how the cellular torsion of a cover with
deck group `H`, read in the total ring of fractions of `ℤ[H]`, is compared with a torsion read in a
total ring of fractions of a completion of `ℤ[H]`.

## Main definitions

* `TauCeti.cellularReidemeisterTorsion`: the torsion of the based cellular chain complex of the
  cover, for chosen lifts and numberings of the cells.
* `TauCeti.cellularTorsionClass`: its class modulo signs and deck monomials, which does not depend
  on these choices.

## Main results

* `TauCeti.cellularReidemeisterTorsion_eq_mul_of_eq_smul`: the change of the torsion under
  translations of the lifts.
* `TauCeti.mk_cellularReidemeisterTorsion_eq`, `TauCeti.mk_cellularReidemeisterTorsion`: the class
  of the torsion does not depend on the lifts and numberings of the cells.
* `TauCeti.mk_cellularReidemeisterTorsion_eq_zero_iff`: for finite-dimensional `C`, a component
  of the torsion is `0` exactly when the cellular complex with coefficients in that residue field
  is not acyclic.
* `TauCeti.map_cellularReidemeisterTorsion`, `TauCeti.map_cellularTorsionClass`: naturality of the
  cellular torsion and of its class in the reduced Artinian ring.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426 (the torsion of the
  based cellular chain complex of a cover, well defined up to signs and the images of the deck
  transformations).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, Chapter II (the torsion of
  a CW complex with coefficients in a ring homomorphism out of the group ring of the deck group of
  a cover).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002), §1.5,
  pp. 213–214, and Appendix A, pp. 239–240 (the cellular torsion of an abelian cover in the total
  ring of fractions of the group ring, modulo signs and deck monomials, with zero components where
  the complex is not acyclic).
-/

public section

noncomputable section

open CategoryTheory Module Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (C : Set B) {G : Type w} [CommGroup G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex C] (R : Type w) [CommRing R]
  {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]

section Lifts

variable (s : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
  (hs : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s n i)).1 = i) {k : ℕ → ℕ}
  (e : ∀ n, cell C n ≃ Fin (k n))

/-- **The cellular Reidemeister torsion of a cover.** For lifts `s n i` of the cells of `C`,
numbered by `e n`, and a ring homomorphism `f : R[G] →+* Q` into a reduced Artinian ring, the
componentwise torsion along `f` of the cellular chain complex of the lift `p ⁻¹' C`, based by the
lifted cells over the group ring `R[G]`. Its component in each residue field of `Q` is the torsion
of the cellular complex with coefficients in that field. When `C` has cells in only finitely many
dimensions, a component is `0` exactly when that complex is not acyclic; when `C` has cells in
infinitely many dimensions, the torsion is `0`. -/
def cellularReidemeisterTorsion (f : MonoidAlgebra R G →+* Q) : Q :=
  (cellularChainComplexGroupRing C hG R).componentwiseReidemeisterTorsion
    (cellularChainComplexGroupRingBasis C hG R s hs e) f

/-- The cellular torsion is the componentwise torsion of the based cellular chain complex over the
group ring. -/
theorem cellularReidemeisterTorsion_def (f : MonoidAlgebra R G →+* Q) :
    cellularReidemeisterTorsion C hG R s hs e f =
      (cellularChainComplexGroupRing C hG R).componentwiseReidemeisterTorsion
        (cellularChainComplexGroupRingBasis C hG R s hs e) f :=
  (rfl)

variable {C hG R s hs e}

omit [T2Space B] in
/-- The degrees of nonzero rank of the cellular basis are the dimensions of the cells of `C`, so
there are finitely many of them exactly when `C` is finite-dimensional. -/
private theorem finite_extendRank_ne_zero_iff (e : ∀ n, cell C n ≃ Fin (k n)) :
    {i : ℤ | extendRank k i ≠ 0}.Finite ↔ RelCWComplex.FiniteDimensional C := by
  have : {i : ℤ | extendRank k i ≠ 0} = Nat.cast '' {n | Nonempty (cell C n)} := by
    ext i
    cases i with
    | ofNat n =>
      simp [(e n).nonempty_congr, ← Fin.pos_iff_nonempty, Nat.pos_iff_ne_zero]
    | negSucc n => simp
  simp only [this, Set.finite_image_iff Nat.cast_injective.injOn, ← not_isEmpty_iff,
    ← Filter.eventually_cofinite, Nat.cofinite_eq_atTop]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.eventually_isEmpty_cell⟩

/-- **Naturality of the cellular torsion.** A ring homomorphism `g : Q →+* Q'` between reduced
Artinian rings carries the cellular torsion along `f` to the cellular torsion along `g ∘ f`, for
the same lifts and numberings of the cells. -/
theorem map_cellularReidemeisterTorsion {Q' : Type*} [CommRing Q'] [IsArtinianRing Q']
    [IsReduced Q'] (f : MonoidAlgebra R G →+* Q) (g : Q →+* Q') :
    g (cellularReidemeisterTorsion C hG R s hs e f) =
      cellularReidemeisterTorsion C hG R s hs e (g.comp f) :=
  HomologicalComplex.map_componentwiseReidemeisterTorsion g

/-- The cellular torsion is `0` when `C` has cells in infinitely many dimensions. -/
@[simp]
theorem cellularReidemeisterTorsion_of_not_finiteDimensional
    (hn : ¬RelCWComplex.FiniteDimensional C)
    (f : MonoidAlgebra R G →+* Q) : cellularReidemeisterTorsion C hG R s hs e f = 0 :=
  HomologicalComplex.componentwiseReidemeisterTorsion_of_not_finite
    ((finite_extendRank_ne_zero_iff e).not.2 hn)

/-- When `C` has cells in only finitely many dimensions, the component of the cellular torsion in a
residue field of `Q` is `0` exactly when the cellular complex with coefficients in that field is
not acyclic. -/
theorem mk_cellularReidemeisterTorsion_eq_zero_iff [RelCWComplex.FiniteDimensional C]
    (f : MonoidAlgebra R G →+* Q) (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (cellularReidemeisterTorsion C hG R s hs e f) = 0 ↔
      ¬((cellularChainComplexGroupRing C hG R).matrixBaseChange
        (cellularChainComplexGroupRingBasis C hG R s hs e)
          ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic :=
  HomologicalComplex.mk_componentwiseReidemeisterTorsion_eq_zero_iff
    ((finite_extendRank_ne_zero_iff e).2 ‹_›) m

/-- In degree `n ≥ 0`, translating the lifts `s n i` by `g n i` and keeping the numbering
multiplies the cellular basis by the deck monomials, so the determinant of the new basis with
respect to the old one is the deck monomial of `∏ᵢ g n i`. -/
private theorem det_cellularChainComplexGroupRingBasis_natCast_of_eq_smul
    {s' : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n}
    {hs' : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s' n i)).1 = i}
    {g : ∀ n, cell C n → G}
    (hss' : letI := cwComplexPreimage C hG.isCoveringMap
      ∀ n i, letI := cellPreimageMulAction C hG n; s' n i = g n i • s n i) (n : ℕ) :
    (cellularChainComplexGroupRingBasis C hG R s hs e n).det
        (cellularChainComplexGroupRingBasis C hG R s' hs' e n) =
      MonoidAlgebra.of R G (∏ᶠ i, g n i) := by
  have hb : cellularChainComplexGroupRingBasis C hG R s' hs' e n =
      (cellularChainComplexGroupRingBasis C hG R s hs e n).unitsSMul
        fun j ↦ (MonoidAlgebra.of R G).toHomUnits (g n ((e n).symm j)) :=
    Basis.eq_of_apply_eq fun j ↦ by
      rw [cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul C hG R s hs e hss',
        Basis.unitsSMul_apply, Equiv.apply_symm_apply, Units.smul_def,
        MonoidHom.coe_toHomUnits]
  rw [hb, Basis.det_unitsSMul_self, ← finprod_comp_equiv (e n).symm,
    finprod_eq_prod_of_fintype, map_prod]
  simp only [MonoidHom.coe_toHomUnits]

/-- In negative degrees the cellular bases are empty, so the determinant of one with respect to
another is `1`, whatever the lifts and numberings. -/
private theorem det_cellularChainComplexGroupRingBasis_negSucc
    {s' : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n}
    {hs' : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s' n i)).1 = i}
    {e' : ∀ n, cell C n ≃ Fin (k n)} (j : ℕ) :
    (cellularChainComplexGroupRingBasis C hG R s hs e (Int.negSucc j)).det
        (cellularChainComplexGroupRingBasis C hG R s' hs' e' (Int.negSucc j)) = 1 := by
  simp [Basis.det_isEmpty]

/-- **Translating the lifts multiplies the cellular torsion by a deck monomial.** If the lifts
`s'` are the translates `g n i • s n i` of the lifts `s`, then the cellular torsion for `s'` is the
cellular torsion for `s` times the image under `f` of the deck monomial of
`∏ₙ (∏ᵢ g n i) ^ (-1) ^ n`. In particular, moving the lift of a `0`-cell by `g` multiplies the
torsion by `[g]`, and moving the lift of a `1`-cell by `g` multiplies it by `[g]⁻¹`. -/
theorem cellularReidemeisterTorsion_eq_mul_of_eq_smul
    {s' : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n}
    {hs' : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s' n i)).1 = i}
    {g : ∀ n, cell C n → G}
    (hss' : letI := cwComplexPreimage C hG.isCoveringMap
      ∀ n i, letI := cellPreimageMulAction C hG n; s' n i = g n i • s n i)
    (f : MonoidAlgebra R G →+* Q) :
    cellularReidemeisterTorsion C hG R s' hs' e f =
      f (MonoidAlgebra.of R G (∏ᶠ n : ℕ, (∏ᶠ i, g n i) ^ ((-1 : ℤ) ^ n))) *
        cellularReidemeisterTorsion C hG R s hs e f := by
  by_cases hn : {i | extendRank k i ≠ 0}.Finite
  swap
  · simp [cellularReidemeisterTorsion,
      HomologicalComplex.componentwiseReidemeisterTorsion_of_not_finite hn]
  rw [cellularReidemeisterTorsion, cellularReidemeisterTorsion,
    HomologicalComplex.componentwiseReidemeisterTorsion_eq_mul_finprod_det
      (c := cellularChainComplexGroupRingBasis C hG R s hs e), mul_comm]
  congr 2
  -- The unit factor of degree `i` is the deck monomial of `Γ n = (∏ᵢ g n i) ^ (-1) ^ n` in degree
  -- `i = n ≥ 0`, and `1` in negative degrees, where the bases are empty.
  set Γ : ℕ → G := fun n ↦ (∏ᶠ i, g n i) ^ ((-1 : ℤ) ^ n)
  set m := (MonoidAlgebra.of R G).toHomUnits
  set F : ℤ → (MonoidAlgebra R G)ˣ := fun i ↦
    ((cellularChainComplexGroupRingBasis C hG R s hs e i).isUnit_det
      (cellularChainComplexGroupRingBasis C hG R s' hs' e i)).unit ^ (i.negOnePow : ℤ)
  have hF_nat (n : ℕ) : F n = m (Γ n) := by
    simp only [F, Γ, map_zpow, Int.coe_negOnePow_natCast]
    congr 1
    exact Units.ext (det_cellularChainComplexGroupRingBasis_natCast_of_eq_smul hss' n)
  have hF_neg (i : ℤ) (hi : i < 0) : F i = 1 := by
    obtain ⟨j, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
    convert one_zpow ((Int.negSucc j).negOnePow : ℤ)
    exact Units.ext (det_cellularChainComplexGroupRingBasis_negSucc j)
  -- The factors of positive degree are finitely many.
  have hΓ : (Function.mulSupport Γ).Finite := by
    refine (hn.preimage Nat.cast_injective.injOn).subset fun n hΓn ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, extendRank_natCast]
    intro hk
    have : IsEmpty (cell C n) := (e n).isEmpty_congr.mpr (by rw [hk]; infer_instance)
    exact hΓn (by simp [Γ, finprod_of_isEmpty])
  have hF : ∏ᶠ i : ℤ, F i = ∏ᶠ n : ℕ, F n :=
    (finprod_comp_eq_of_injective Nat.cast_injective F fun i hi ↦
      hF_neg i (not_le.mp fun h ↦ hi ⟨i.toNat, Int.toNat_of_nonneg h⟩)).symm
  rw [hF, finprod_congr hF_nat, ← m.map_finprod hΓ, MonoidHom.coe_toHomUnits]

/-- **The cellular torsion is well defined modulo signs and deck monomials.** For any two choices
of lifts and numberings of the cells of `C`, the cellular torsions have the same class modulo
signs and the images under `f` of the deck monomials. -/
theorem mk_cellularReidemeisterTorsion_eq
    {s' : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n}
    {hs' : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s' n i)).1 = i} {k' : ℕ → ℕ}
    (e' : ∀ n, cell C n ≃ Fin (k' n)) (f : MonoidAlgebra R G →+* Q) :
    TorsionClass.mk ((Units.map (f : MonoidAlgebra R G →* Q)).comp
        (MonoidAlgebra.of R G).toHomUnits) (cellularReidemeisterTorsion C hG R s' hs' e' f) =
      TorsionClass.mk ((Units.map (f : MonoidAlgebra R G →* Q)).comp
        (MonoidAlgebra.of R G).toHomUnits) (cellularReidemeisterTorsion C hG R s hs e f) := by
  let := cwComplexPreimage C hG.isCoveringMap
  obtain rfl : k' = k := funext fun n ↦ by simpa using Nat.card_congr ((e' n).symm.trans (e n))
  -- Each new lift is a translate of the old lift of the same cell.
  choose g hg using fun n i ↦ (exists_smul_eq_iff_cellPreimageEquiv_fst_eq C hG (s n i)
    (s' n i)).2 (by rw [hs, hs'])
  refine TorsionClass.mk_componentwiseReidemeisterTorsion_eq_of_mk_det_eq_one
    (m := (MonoidAlgebra.of R G).toHomUnits) (fun _ ↦ rfl) fun i ↦ ?_
  cases i with
  | ofNat n =>
    -- The new basis is the old one, permuted and rescaled by deck monomials.
    refine TorsionClass.mk_det_eq_one_of_eq_smul _ ((e' n).symm.trans (e n))
      (u := fun j ↦ (MonoidAlgebra.of R G).toHomUnits (g n ((e' n).symm j)))
      (fun j ↦ (mem_signedMonomialSubgroup _ _).2 ⟨_, Or.inl rfl⟩) fun j ↦ ?_
    rw [MonoidHom.coe_toHomUnits]
    exact cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul C hG R s hs e
      (fun n i ↦ (hg n i).symm) n j
  | negSucc n =>
    -- In negative degrees the bases are empty.
    rw [det_cellularChainComplexGroupRingBasis_negSucc, map_one]

end Lifts

section Class

variable [RelCWComplex.FiniteType C]

/-- **The cellular torsion class of a cover.** For a CW complex `C` with finitely many cells in each
dimension and a ring homomorphism `f : R[G] →+* Q` into a reduced Artinian ring, the class of the
cellular torsion `TauCeti.cellularReidemeisterTorsion` modulo signs and the images under `f` of the
deck monomials. It does not depend on the lifts and numberings of the cells used to compute it
(`TauCeti.mk_cellularReidemeisterTorsion`). If `C` has cells in infinitely many dimensions, it is
the class of `0`, as the torsion is then `0`. -/
def cellularTorsionClass (f : MonoidAlgebra R G →+* Q) :
    TorsionClass ((Units.map (f : MonoidAlgebra R G →* Q)).comp
      (MonoidAlgebra.of R G).toHomUnits) :=
  haveI (n : ℕ) : Finite (cell C n) := RelCWComplex.FiniteType.finite_cell n
  TorsionClass.mk _ (cellularReidemeisterTorsion C hG R
    (fun _ i ↦ (exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective i).choose)
    (fun _ i ↦ (exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective i).choose_spec)
    (fun n ↦ Finite.equivFin (cell C n)) f)

variable {C hG R}

/-- **The cellular torsion class is the class of the cellular torsion for any lifts and numberings
of the cells.** -/
@[simp]
theorem mk_cellularReidemeisterTorsion
    (s : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
    (hs : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s n i)).1 = i) {k : ℕ → ℕ}
    (e : ∀ n, cell C n ≃ Fin (k n)) (f : MonoidAlgebra R G →+* Q) :
    TorsionClass.mk ((Units.map (f : MonoidAlgebra R G →* Q)).comp
        (MonoidAlgebra.of R G).toHomUnits) (cellularReidemeisterTorsion C hG R s hs e f) =
      cellularTorsionClass C hG R f :=
  mk_cellularReidemeisterTorsion_eq ..

/-- **Naturality of the cellular torsion class.** A ring homomorphism `g : Q →+* Q'` between
reduced Artinian rings carries the cellular torsion class along `f` to the cellular torsion class
along `g ∘ f`. -/
@[simp]
theorem map_cellularTorsionClass {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
    (f : MonoidAlgebra R G →+* Q) (g : Q →+* Q') :
    TorsionClass.map g (fun _ ↦ by ext; simp) (cellularTorsionClass C hG R f) =
      cellularTorsionClass C hG R (g.comp f) := by
  rw [cellularTorsionClass, cellularTorsionClass, TorsionClass.map_mk,
    map_cellularReidemeisterTorsion]

/-- The cellular torsion class is the class of `0` when `C` has cells in infinitely many
dimensions. -/
@[simp]
theorem cellularTorsionClass_of_not_finiteDimensional
    (hn : ¬RelCWComplex.FiniteDimensional C) (f : MonoidAlgebra R G →+* Q) :
    cellularTorsionClass C hG R f = 0 := by
  rw [cellularTorsionClass, cellularReidemeisterTorsion_of_not_finiteDimensional hn,
    TorsionClass.mk_zero]

end Class

end TauCeti
