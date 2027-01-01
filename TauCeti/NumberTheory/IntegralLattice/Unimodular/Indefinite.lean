/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.EvenSublattice
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.NumberTheory.IntegralLattice.RationalForm
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Genus

/-!
# Indefinite unimodular lattices

Two unimodular lattices of the same signature `(t₊, 0, t₋)` with `t₊ > 0` and `t₋ > 0` and of the
same parity are isometric. An odd one is isometric to the standard lattice
`I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`, here the orthogonal sum of the unit lattice of rank `t₊` and
the negated unit lattice of rank `t₋`.

The odd case follows Serre. For a unimodular lattice `L` of either parity, `L ⊕ ⟨1⟩` lies in the
genus of `I_{t₊,t₋} ⊕ ⟨1⟩` (`TauCeti.IntegralLattice.sameGenus_iff_of_isUnimodular`), so the
Hasse–Minkowski theorem makes their rational forms isometric
(`TauCeti.IntegralLattice.SameGenus.form_equivalent`), and Witt cancellation of `⟨1⟩` makes the
rational forms of `L` and `I_{t₊,t₋}` isometric. In the indefinite case the standard lattice
contains the isotropic vector `e₊ + e₋`, so the rational form of `L` is isotropic.
An odd unimodular lattice with isotropic rational form splits as `⟨ε⟩ ⊕ Y` for either sign
`ε = ±1`, with `Y` unimodular and representing `-ε`
(`TauCeti.IntegralLattice.IsUnimodular.exists_isometry_rankOne_orthogonalSum`), so `Y` is odd
again. Choosing `ε` so that `Y` stays indefinite as long as its rank is at least two, induction
on the rank reduces the comparison to rank one, where a unimodular lattice is `⟨1⟩` or `⟨-1⟩`.

The even case reduces to the odd one through neighbours. An even indefinite unimodular lattice
splits as `U ⊕ Y` with `U` the hyperbolic plane and `Y` even unimodular
(`TauCeti.IntegralLattice.IsUnimodular.exists_isometry_hyperbolicPlane_orthogonalSum`). Replacing
`U` by `W = ⟨1⟩ ⊕ ⟨-1⟩` gives the odd lattice `W ⊕ Y` of the same signature, and `U ⊕ Y` is an even
neighbour of it: an even unimodular lattice containing the even sublattice of `W ⊕ Y`. Realising
`U` and `W` with the same form on `ℚ²` (`TauCeti.IntegralLattice.oddPlane`), `W ⊕ Y` has
exactly two even neighbours, `U ⊕ Y` and its image under a reflection of `W`
(`TauCeti.IntegralLattice.oddPlaneSwap`). An isometry `W ⊕ Y ≅ W ⊕ Y'` from the odd classification
therefore carries `U ⊕ Y` onto an even neighbour of `W ⊕ Y'`, isometric to `U ⊕ Y'`.

The hypotheses are needed. The hyperbolic plane `U` and `⟨1⟩ ⊕ ⟨-1⟩` are unimodular of signature
`(1, 0, 1)`, and only the second is odd. Positive definite unimodular lattices of one rank and
parity need not be isometric: `E₈ ⊕ ⟨1⟩` and `I₉` are odd of rank `9`, and `E₈ ⊕ E₈` and `D₁₆⁺` are
even of rank `16`.

## Main results

* `TauCeti.IntegralLattice.IsUnimodular.norm_equivalent_unitLattice_orthogonalSum_neg`: a
  unimodular lattice of signature `(t₊, 0, t₋)` has the rational norm form of `I_{t₊,t₋}`.
* `TauCeti.IntegralLattice.IsUnimodular.not_anisotropic_norm`: an indefinite unimodular lattice
  is isotropic over `ℚ`.
* `TauCeti.IntegralLattice.nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite`: odd
  unimodular lattices with equal signatures, one of them indefinite, are isometric.
* `TauCeti.IntegralLattice.IsUnimodular.nonempty_isometry_unitLattice_orthogonalSum_neg`: an odd
  indefinite unimodular lattice of signature `(t₊, 0, t₋)` is isometric to `I_{t₊,t₋}`.
* `TauCeti.IntegralLattice.oddPlane`, `TauCeti.IntegralLattice.oddPlaneSwap`: the odd plane
  `W = ⟨1⟩ ⊕ ⟨-1⟩` on the space of the hyperbolic plane `U`, with the same form, and its
  reflection in `(1, -1/2)`; for `Y` even, the even sublattice of `W ⊕ Y` lies in `U ⊕ Y`
  (`TauCeti.IntegralLattice.evenSublattice_carrier_le_hyperbolicPlane_orthogonalSum`).
* `TauCeti.IntegralLattice.oddPlaneEquivRankOneOrthogonalSum`: the explicit isometry between the
  odd plane and `⟨1⟩ ⊕ ⟨-1⟩`.
* `TauCeti.IntegralLattice.nonempty_isometry_of_isUnimodular_of_isEven_of_isIndefinite`: even
  unimodular lattices with equal signatures, one of them indefinite, are isometric.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §2.2.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **The rational form of a unimodular lattice is standard.** A unimodular lattice `L` of
signature `(t₊, 0, t₋)`, of either parity and not necessarily indefinite, has rational norm form
isometric to that of `I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`. -/
theorem IsUnimodular.norm_equivalent_unitLattice_orthogonalSum_neg {L : IntegralLattice V}
    (hL : L.IsUnimodular) :
    L.norm.Equivalent
      ((unitLattice (Fin L.sigPos)).orthogonalSum (-unitLattice (Fin L.sigNeg))).norm := by
  set I := (unitLattice (Fin L.sigPos)).orthogonalSum (-unitLattice (Fin L.sigNeg))
  have hR : (rankOne 1).IsUnimodular := (isUnimodular_rankOne_iff 1).mpr isUnit_one
  have hRo : ¬(rankOne 1).IsEven := by rw [isEven_rankOne_iff]; decide
  have hLR : (L.orthogonalSum (rankOne 1)).IsUnimodular :=
    (isUnimodular_orthogonalSum_iff _ _).mpr ⟨hL, hR⟩
  have : (L.orthogonalSum (rankOne 1)).IsNondegenerate := ⟨hLR.nondegenerate⟩
  have hgenus : (L.orthogonalSum (rankOne 1)).SameGenus (I.orthogonalSum (rankOne 1)) :=
    (sameGenus_iff_of_isUnimodular hLR ((isUnimodular_orthogonalSum_iff _ _).mpr
      ⟨isUnimodular_unitLattice_orthogonalSum_neg _ _, hR⟩)).mpr
      ⟨by
        have hI := signature_unitLattice_orthogonalSum_neg (Fin L.sigPos) (Fin L.sigNeg)
        simp only [signature, Prod.mk.injEq, Fintype.card_fin] at hI
        rw [signature_orthogonalSum, signature_orthogonalSum, hI.1, hI.2.1, hI.2.2,
          hL.sigNull_eq_zero],
        iff_of_false (by simp [hRo]) (by simp [hRo])⟩
  have hequiv := hgenus.form_equivalent.toQuadraticMap
  rw [orthogonalSum_form, orthogonalSum_form, LinearMap.BilinForm.toQuadraticMap_prod,
    LinearMap.BilinForm.toQuadraticMap_prod, ← norm_def, ← norm_def, ← norm_def] at hequiv
  have : (rankOne 1).IsNondegenerate := ⟨hR.nondegenerate⟩
  have := (rankOne 1).finiteDimensional
  exact equivalent_of_equivalent_prod_right (nondegenerate_norm _) hequiv

/-- **An indefinite unimodular lattice is isotropic over `ℚ`**: its rational norm form vanishes
at some nonzero vector. -/
theorem IsUnimodular.not_anisotropic_norm {L : IntegralLattice V} (hL : L.IsUnimodular)
    (hind : L.IsIndefinite) : ¬L.norm.Anisotropic := by
  obtain ⟨hpos, hneg⟩ := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have : Nonempty (Fin L.sigPos) := ⟨⟨0, hpos⟩⟩
  have : Nonempty (Fin L.sigNeg) := ⟨⟨0, hneg⟩⟩
  rw [hL.norm_equivalent_unitLattice_orthogonalSum_neg.anisotropic_iff]
  exact not_anisotropic_norm_unitLattice_orthogonalSum_neg _ _

/-- The sign `ε` of the line split off in the induction: `ε = 1` when `t₊ ≥ 2`, and `ε = -1`
otherwise. -/
private theorem exists_isUnit_rankOne_sig (r : ℕ) : ∃ ε : ℤ, IsUnit ε ∧
    ((rankOne ε).sigPos = 1 ∧ (rankOne ε).sigNeg = 0 ∧ 2 ≤ r ∨
      (rankOne ε).sigPos = 0 ∧ (rankOne ε).sigNeg = 1 ∧ r ≤ 1) := by
  by_cases h : 2 ≤ r
  · have h1 := rankOne_signature_of_pos (a := 1) one_pos
    simp only [signature, Prod.mk.injEq] at h1
    exact ⟨1, isUnit_one, .inl ⟨h1.1, h1.2.2, h⟩⟩
  · have h1 := rankOne_signature_of_neg (a := -1) (by norm_num)
    simp only [signature, Prod.mk.injEq] at h1
    exact ⟨-1, isUnit_one.neg, .inr ⟨h1.1, h1.2.2, by omega⟩⟩

/-- The comparison, by strong induction on the rank `n + 2`. Both lattices split as `⟨ε⟩ ⊕ Y`
with `Y` odd and unimodular, with `ε = 1` when `t₊ ≥ 2` and `ε = -1` otherwise; then `Y` is
indefinite unless it has rank one. -/
private theorem nonempty_isometry_of_finrank_eq_add_two (n : ℕ) :
    ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      {L : IntegralLattice V} {M : IntegralLattice W}, finrank ℤ L = n + 2 →
      L.IsUnimodular → M.IsUnimodular → ¬L.IsEven → ¬M.IsEven → L.IsIndefinite →
      L.signature = M.signature → Nonempty (Isometry L M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V W _ _ _ _ L M hrank hL hM hLo hMo hind hsig
  have hsig' := hsig
  simp only [signature, Prod.mk.injEq] at hsig'
  obtain ⟨hp, hz, hn⟩ := hsig'
  have hind' := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have hMind : M.IsIndefinite :=
    M.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mpr ⟨hp ▸ hind'.1, hn ▸ hind'.2⟩
  have hLrank : L.sigPos + L.sigNeg = n + 2 := by
    have := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier, hL.sigNull_eq_zero] at this
    omega
  obtain ⟨ε, hε, hεsig⟩ := exists_isUnit_rankOne_sig L.sigPos
  obtain ⟨S, hSu, ⟨y, hy⟩, ⟨e⟩⟩ := hL.exists_isometry_rankOne_orthogonalSum hLo
    (hL.not_anisotropic_norm hind) hε
  obtain ⟨T, hTu, ⟨z, hz'⟩, ⟨f⟩⟩ := hM.exists_isometry_rankOne_orthogonalSum hMo
    (hM.not_anisotropic_norm hMind) hε
  -- The complements have equal signatures, and rank one less.
  have hYp := e.sigPos_eq
  have hYz := e.sigNull_eq
  have hYn := e.sigNeg_eq
  have hZp := f.sigPos_eq
  have hZz := f.sigNull_eq
  have hZn := f.sigNeg_eq
  have hYr := e.finrank_carrier_eq
  have hZr := f.finrank_carrier_eq
  rw [sigPos_orthogonalSum] at hYp hZp
  rw [sigNull_orthogonalSum] at hYz hZz
  rw [sigNeg_orthogonalSum] at hYn hZn
  rw [finrank_orthogonalSum, finrank_rankOne] at hYr hZr
  have hMrank : finrank ℤ M = n + 2 := (L.finrank_eq_of_signature_eq hsig) ▸ hrank
  have hεodd : Odd (-ε) := by rcases Int.isUnit_iff.mp hε with rfl | rfl <;> decide
  obtain ⟨g⟩ : Nonempty (Isometry
      (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S))
      (ofIntegralForm (M.integralForm.restrict T) (M.isSymm_integralForm.restrict T))) := by
    rcases n with _ | m
    · rw [isUnimodular_iff_discriminant_eq_one] at hSu hTu
      refine nonempty_isometry_of_finrank_le_one (by omega) (by omega) ?_
      simp only [determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hSu, hTu]
      congr 2
      omega
    · refine ih m (by omega) (by omega) hSu hTu (not_isEven_of_odd_integralNorm _ (hy ▸ hεodd))
        (not_isEven_of_odd_integralNorm _ (hz' ▸ hεodd))
        ((isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mpr ⟨by omega, by omega⟩) ?_
      simp only [signature, Prod.mk.injEq]
      omega
  exact ⟨e.symm.trans (((Isometry.refl _).orthogonalSum g).trans f)⟩

/-- **Odd indefinite unimodular lattices are classified by their signature.** Two odd unimodular
lattices with equal signatures, one of them indefinite, are isometric. -/
theorem nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite {L : IntegralLattice V}
    {M : IntegralLattice W} (hL : L.IsUnimodular) (hM : M.IsUnimodular) (hLo : ¬L.IsEven)
    (hMo : ¬M.IsEven) (hind : L.IsIndefinite) (hsig : L.signature = M.signature) :
    Nonempty (Isometry L M) := by
  have hrank : finrank ℤ L = finrank ℤ L - 2 + 2 := by
    have := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier] at this
    have := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
    omega
  exact nonempty_isometry_of_finrank_eq_add_two _ hrank hL hM hLo hMo hind hsig

/-- **The normal form of an odd indefinite unimodular lattice.** An odd indefinite unimodular
lattice of signature `(t₊, 0, t₋)` is isometric to `I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`, the
orthogonal sum of the unit lattice of rank `t₊` and the negated unit lattice of rank `t₋`. -/
theorem IsUnimodular.nonempty_isometry_unitLattice_orthogonalSum_neg {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hodd : ¬L.IsEven) (hind : L.IsIndefinite) :
    Nonempty (Isometry L
      ((unitLattice (Fin L.sigPos)).orthogonalSum (-unitLattice (Fin L.sigNeg)))) := by
  have : Nonempty (Fin L.sigPos) :=
    ⟨⟨0, (L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind).1⟩⟩
  refine nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite hL
    (isUnimodular_unitLattice_orthogonalSum_neg _ _) hodd
    (not_isEven_unitLattice_orthogonalSum_neg _ _) hind ?_
  rw [signature_unitLattice_orthogonalSum_neg, Fintype.card_fin, Fintype.card_fin, signature,
    hL.sigNull_eq_zero]

/-! ### The even case

Write `U` for the hyperbolic plane on `ℚ²`, with form `x₀y₁ + x₁y₀`, and `W` for the odd plane
`⟨1⟩ ⊕ ⟨-1⟩` realised on the same space with the same form, spanned by `(1, 1/2)` and `(1, -1/2)`.
In the coordinates `a = x₀` and `b = 2x₁`, both are lattices of integral pairs `(a, b)`: `U` is
cut out by `b` even and `W` by `a + b` even. For an even unimodular `Y`, the even sublattice of
the odd lattice `W ⊕ Y` consists of the vectors with `a` and `b` even, and the even lattices
with the same form properly containing it are `U ⊕ Y` and its image under the swap
`(a, b) ↦ (b, a)` of `W`, the reflection of `W` in `(1, -1/2)`.
-/

section Even

/-- The odd plane `W = ⟨1⟩ ⊕ ⟨-1⟩`, realised on the ambient space `ℚ²` of the hyperbolic plane
with the same form `x₀y₁ + x₁y₀`: it is spanned by `(1, 1/2)` and `(1, -1/2)`, of norms `1` and
`-1`. -/
noncomputable def oddPlane : IntegralLattice (Fin 2 → ℚ) :=
  ofBasis (basisOfLinearIndependentOfCardEqFinrank (b := ![![1, 1 / 2], ![1, -1 / 2]])
      (LinearIndependent.pair_iff.mpr fun s t h ↦ by
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        constructor <;> linarith)
      (by simp))
    hyperbolicPlane.form hyperbolicPlane.isSymm fun i j ↦ Submodule.mem_one.mpr <| by
      fin_cases i <;> fin_cases j
      exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]

/-- The odd plane carries the form of the hyperbolic plane. -/
@[simp]
theorem oddPlane_form : oddPlane.form = hyperbolicPlane.form :=
  ofBasis_form _ _ _ _

/-- The norm on the odd plane is twice the product of its coordinates. -/
@[simp]
theorem oddPlane_norm_apply (x : Fin 2 → ℚ) : oddPlane.norm x = 2 * x 0 * x 1 := by
  rw [norm_apply, oddPlane_form, ← norm_apply, hyperbolicPlane_norm_apply]

/-- In the coordinates `a = x₀` and `b = 2x₁`, the odd plane is the set of integral `(a, b)` with
`a + b` even. -/
@[simp]
theorem mem_oddPlane_carrier_iff (x : Fin 2 → ℚ) :
    x ∈ oddPlane.carrier ↔ ∃ a b : ℤ, x 0 = a ∧ 2 * x 1 = b ∧ Even (a + b) := by
  rw [oddPlane, ofBasis_carrier, Submodule.mem_span_range_iff_exists_fun,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0 + c 1, c 0 - c 1, ?_, ?_, ⟨c 0, by ring⟩⟩
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
      ring
  · rintro ⟨a, b, ha, hb, k, hk⟩
    refine ⟨![k, a - k], funext fun i ↦ ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_two, ha]
    · simp [Fin.sum_univ_two]
      have : (b : ℚ) = k + k - a := by exact_mod_cast (by omega : b = k + k - a)
      linarith

/-- The odd plane is unimodular. -/
theorem isUnimodular_oddPlane : oddPlane.IsUnimodular := by
  refine (isUnimodular_iff_dualCarrier_le _).mpr fun x hx ↦ ?_
  rw [LinearMap.BilinForm.mem_dualSubmodule] at hx
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx ![1, 1 / 2]
    ((mem_oddPlane_carrier_iff _).mpr ⟨1, 1, by simp, by norm_num, by decide⟩))
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hx ![1, -1 / 2]
    ((mem_oddPlane_carrier_iff _).mpr ⟨1, -1, by simp, by norm_num, by decide⟩))
  simp only [oddPlane_form, hyperbolicPlane_form_apply, algebraMap_int_eq, eq_intCast,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm hn
  refine (mem_oddPlane_carrier_iff x).mpr ⟨m - n, m + n, ?_, ?_, ⟨m, by ring⟩⟩
  · push_cast
    linarith
  · push_cast
    linarith

/-- The odd plane has discriminant one. -/
@[simp]
theorem oddPlane_discriminant : oddPlane.discriminant = 1 :=
  oddPlane.isUnimodular_iff_discriminant_eq_one.mp isUnimodular_oddPlane

/-- The odd plane is nondegenerate. -/
instance instIsNondegenerateOddPlane : oddPlane.IsNondegenerate :=
  ⟨isUnimodular_oddPlane.nondegenerate⟩

/-- The odd plane is isometric to `⟨1⟩ ⊕ ⟨-1⟩`: the isometry sends its basis vectors `(1, 1/2)`
and `(1, -1/2)` to `(1, 0)` and `(0, 1)`. -/
noncomputable def oddPlaneEquivRankOneOrthogonalSum :
    Isometry oddPlane ((rankOne 1).orthogonalSum (rankOne (-1))) where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := fun x ↦ (x 0 / 2 + x 1, x 0 / 2 - x 1)
          invFun := fun p ↦ ![p.1 + p.2, (p.1 - p.2) / 2]
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun p ↦ by ext <;> simp <;> ring
          map_add' := fun x y ↦ by ext <;> simp <;> ring
          map_smul' := fun c x ↦ by ext <;> simp <;> ring }
      map_app' := fun x y ↦ by simp; ring }
  map_carrier := by
    ext p
    rw [Submodule.mem_map_equiv]
    -- The inverse of the scalar-restricted equivalence is `invFun` by definition.
    change ![p.1 + p.2, (p.1 - p.2) / 2] ∈ oddPlane.carrier ↔
      p ∈ ((rankOne 1).orthogonalSum (rankOne (-1))).carrier
    rw [mem_oddPlane_carrier_iff, orthogonalSum_carrier, Submodule.mem_prod,
      mem_rankOne_carrier_iff, mem_rankOne_carrier_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨a, b, ha, hb, k, hk⟩
      have hk' : (a : ℚ) + b = k + k := by exact_mod_cast hk
      exact ⟨⟨k, by linarith⟩, ⟨k - b, by push_cast; linarith⟩⟩
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      exact ⟨s + t, s - t, by push_cast; linarith, by push_cast; linarith, ⟨s, by ring⟩⟩

/-- The isometry `W ≅ ⟨1⟩ ⊕ ⟨-1⟩`, evaluated: `(x₀, x₁) ↦ (x₀/2 + x₁, x₀/2 - x₁)`. -/
@[simp]
theorem oddPlaneEquivRankOneOrthogonalSum_apply (x : Fin 2 → ℚ) :
    oddPlaneEquivRankOneOrthogonalSum x = (x 0 / 2 + x 1, x 0 / 2 - x 1) :=
  (rfl)

/-- The inverse isometry `⟨1⟩ ⊕ ⟨-1⟩ ≅ W`, evaluated: `(s, t) ↦ (s + t, (s - t)/2)`. -/
@[simp]
theorem oddPlaneEquivRankOneOrthogonalSum_symm_apply (p : ℚ × ℚ) :
    oddPlaneEquivRankOneOrthogonalSum.symm p = ![p.1 + p.2, (p.1 - p.2) / 2] := by
  rw [Isometry.coe_symm]
  rfl

/-- The basis vector `(1, -1/2)` lies in the odd plane. -/
private theorem mem_oddPlane_carrier_negBasisVector :
    (![1, -1 / 2] : Fin 2 → ℚ) ∈ oddPlane.carrier :=
  (mem_oddPlane_carrier_iff _).mpr ⟨1, -1, by simp, by norm_num, by decide⟩

/-- The basis vector `(1, -1/2)` of the odd plane has norm `-1`. -/
private theorem integralNorm_oddPlane_negBasisVector :
    oddPlane.integralNorm ⟨_, mem_oddPlane_carrier_negBasisVector⟩ = -1 := by
  apply Int.cast_injective (α := ℚ)
  rw [integralNorm_cast, oddPlane_norm_apply]
  norm_num

/-- The odd plane is odd: `(1, -1/2)` has norm `-1`. -/
theorem not_isEven_oddPlane : ¬oddPlane.IsEven :=
  not_isEven_of_odd_integralNorm _ (x := ⟨_, mem_oddPlane_carrier_negBasisVector⟩)
    (by rw [integralNorm_oddPlane_negBasisVector]; decide)

/-- The odd plane has signature `(1, 0, 1)`. -/
@[simp]
theorem oddPlane_signature : oddPlane.signature = (1, 0, 1) :=
  (signature_eq_of_equivalent (L := oddPlane) (M := hyperbolicPlane)
    (by rw [oddPlane_form]; exact ⟨.refl _⟩)).trans hyperbolicPlane_signature

/-- The signed determinant of the odd plane is `-1`. -/
@[simp]
theorem oddPlane_determinant : oddPlane.determinant = -1 := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ ↦ s.2.2) oddPlane_signature
  simp only at h
  rw [determinant_eq_neg_one_pow_sigNeg_mul_discriminant, h, oddPlane_discriminant]
  norm_num

/-- For `y` in an even lattice `Y` and `h` with integral coordinates `a = h₀` and `b = 2h₁`, if
`(h, y)` has even norm for the form of `W ⊕ Y`, then `ab` is even. -/
private theorem even_mul_of_norm_orthogonalSum_eq_two_mul {Y : IntegralLattice V}
    (hY : Y.IsEven) {h : Fin 2 → ℚ} {y : V} (hy : y ∈ Y.carrier) {a b z : ℤ} (ha : h 0 = a)
    (hb : 2 * h 1 = b) (hz : (oddPlane.orthogonalSum Y).norm (h, y) = 2 * z) : Even (a * b) := by
  obtain ⟨w, hw⟩ := hY.exists_norm_eq_two_mul ⟨y, hy⟩
  rw [norm_orthogonalSum, oddPlane_norm_apply] at hz
  simp only at hz hw
  refine ⟨z - w, ?_⟩
  have : (a : ℚ) * b = z - w + (z - w) := by rw [← ha, ← hb]; linarith
  exact_mod_cast this

/-- The even sublattice of `W ⊕ Y`, for `Y` even, lies in `U ⊕ Y`. -/
theorem evenSublattice_carrier_le_hyperbolicPlane_orthogonalSum {Y : IntegralLattice V}
    (hY : Y.IsEven) :
    (oddPlane.orthogonalSum Y).evenSublattice.carrier ≤
      (hyperbolicPlane.orthogonalSum Y).carrier := by
  intro x hxe
  have hx := evenSublattice_carrier_le _ hxe
  obtain ⟨z, hz⟩ := (even_integralNorm_iff _ ⟨x, hx⟩).mp
    ((mem_evenSublattice_carrier_iff _ ⟨x, hx⟩).mp hxe)
  rw [orthogonalSum_carrier, Submodule.mem_prod] at hx
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨a, b, ha, hb, hab⟩ := (mem_oddPlane_carrier_iff _).mp hx₁
  have hb' : Even b := by
    have := Int.even_add.mp hab
    rcases Int.even_mul.mp (even_mul_of_norm_orthogonalSum_eq_two_mul hY hx₂ ha hb hz) with h | h
      <;> tauto
  obtain ⟨k, rfl⟩ := hb'
  rw [orthogonalSum_carrier]
  refine Submodule.mem_prod.mpr ⟨(mem_hyperbolicPlane_carrier_iff _).mpr fun i ↦ ?_, hx₂⟩
  fin_cases i
  · exact ⟨a, ha.symm⟩
  · exact ⟨k, by push_cast at hb; simp; linarith⟩

/-- The swap `(a, b) ↦ (b, a)` of the coordinates `a = x₀` and `b = 2x₁` of the odd plane: the
reflection in its basis vector `(1, -1/2)` of norm `-1`. -/
noncomputable def oddPlaneSwap : Isometry oddPlane oddPlane :=
  -- The reflection in a vector of norm `-2` of the odd plane scaled by `2`.
  (negRootReflection (L := (2 : ℤ) • oddPlane) ⟨_, mem_oddPlane_carrier_negBasisVector⟩
    (by rw [integralNorm_smul_apply, integralNorm_oddPlane_negBasisVector]; norm_num)).ofSmul
    two_ne_zero

/-- The swap of the odd plane, evaluated: `(x₀, x₁) ↦ (2x₁, x₀/2)`. -/
@[simp]
theorem oddPlaneSwap_apply (x : Fin 2 → ℚ) : oddPlaneSwap x = ![2 * x 1, x 0 / 2] := by
  rw [oddPlaneSwap, Isometry.ofSmul_apply, negRootReflection_apply, smul_form]
  ext i
  fin_cases i <;> simp [oddPlane_form, hyperbolicPlane_form_apply] <;> ring

/-- The swap of the odd plane is an involution in its isometry group. -/
@[simp]
theorem oddPlaneSwap_mul_self : oddPlaneSwap * oddPlaneSwap = 1 := by
  ext x i
  fin_cases i <;> simp [mul_div_cancel₀]

/-- The swap of the odd plane is its own inverse. -/
@[simp]
theorem oddPlaneSwap_symm : oddPlaneSwap.symm = oddPlaneSwap :=
  (Isometry.inv_def _).symm.trans (inv_eq_of_mul_eq_one_right oddPlaneSwap_mul_self)

/-- An even lattice `N` with the form of `W ⊕ Y` which contains the even sublattice of `W ⊕ Y`.
When `Y` is even and unimodular, these are the even sublattice itself and the even unimodular
neighbours of the odd lattice `W ⊕ Y`. -/
private def IsEvenOverlatticeOfEvenSublattice (Y : IntegralLattice V)
    (N : IntegralLattice ((Fin 2 → ℚ) × V)) : Prop :=
  N.IsEven ∧ N.form = (oddPlane.orthogonalSum Y).form ∧
    (oddPlane.orthogonalSum Y).evenSublattice.carrier ≤ N.carrier

/-- For `Y` even, a lattice as in `IsEvenOverlatticeOfEvenSublattice` contains `(h, y)` whenever
`y ∈ Y` and `h` has even first and integral second coordinate. -/
private theorem IsEvenOverlatticeOfEvenSublattice.mem {Y : IntegralLattice V} (hY : Y.IsEven)
    {N : IntegralLattice ((Fin 2 → ℚ) × V)} (hN : IsEvenOverlatticeOfEvenSublattice Y N)
    {h : Fin 2 → ℚ} {y : V} {s t : ℤ} (hs : h 0 = 2 * s) (ht : h 1 = t) (hy : y ∈ Y.carrier) :
    (h, y) ∈ N.carrier := by
  have hmem : (h, y) ∈ (oddPlane.orthogonalSum Y).carrier := by
    rw [orthogonalSum_carrier]
    exact Submodule.mem_prod.mpr ⟨(mem_oddPlane_carrier_iff _).mpr
      ⟨2 * s, 2 * t, by simp [hs], by simp [ht], ⟨s + t, by ring⟩⟩, hy⟩
  refine hN.2.2 <| (mem_evenSublattice_carrier_iff _ ⟨_, hmem⟩).mpr <|
    (even_integralNorm_iff _ _).mpr ?_
  obtain ⟨w, hw⟩ := hY.exists_norm_eq_two_mul ⟨y, hy⟩
  refine ⟨2 * s * t + w, ?_⟩
  rw [norm_orthogonalSum, oddPlane_norm_apply]
  simp only [hs, ht] at hw ⊢
  rw [hw]
  push_cast
  ring

/-- For `Y` even and unimodular, the vectors of a lattice `N` as in
`IsEvenOverlatticeOfEvenSublattice` have integral plane coordinates `a = x₀` and `b = 2x₁` with
`ab` even, and their second component lies in `Y`. -/
private theorem IsEvenOverlatticeOfEvenSublattice.exists_coord {Y : IntegralLattice V}
    (hY : Y.IsUnimodular) (hYe : Y.IsEven) {N : IntegralLattice ((Fin 2 → ℚ) × V)}
    (hN : IsEvenOverlatticeOfEvenSublattice Y N) {q : (Fin 2 → ℚ) × V} (hq : q ∈ N.carrier) :
    ∃ a b : ℤ, q.1 0 = a ∧ 2 * q.1 1 = b ∧ q.2 ∈ Y.carrier ∧ Even (a * b) := by
  have hint : ∀ x ∈ N.carrier, N.form q x ∈ (1 : Submodule ℤ ℚ) := fun x hx ↦
    (LinearMap.BilinForm.mem_dualSubmodule _).mp (N.le_dual hq) x hx
  have happ : ∀ x, N.form q x = q.1 0 * x.1 1 + q.1 1 * x.1 0 + Y.form q.2 x.2 := fun x ↦ by
    rw [hN.2.1, orthogonalSum_form, LinearMap.BilinForm.prod_apply, oddPlane_form,
      hyperbolicPlane_form_apply]
  have hq₂ : q.2 ∈ Y.carrier := (isUnimodular_iff_dualCarrier_le _).mp hY <|
    (LinearMap.BilinForm.mem_dualSubmodule _).mpr fun y hy ↦ by
      simpa [happ] using hint (0, y) (hN.mem hYe (s := 0) (t := 0) (by simp) (by simp) hy)
  obtain ⟨a, ha₀⟩ := Submodule.mem_one.mp
    (hint (![0, 1], 0) (hN.mem hYe (s := 0) (t := 1) (by simp) (by simp) Y.carrier.zero_mem))
  obtain ⟨b, hb₀⟩ := Submodule.mem_one.mp
    (hint (![2, 0], 0) (hN.mem hYe (s := 1) (t := 0) (by simp) (by simp) Y.carrier.zero_mem))
  have ha : q.1 0 = a := by simpa [happ] using ha₀.symm
  have hb : 2 * q.1 1 = b := by
    have : (b : ℚ) = q.1 1 * 2 := by simpa [happ] using hb₀
    rw [this]; ring
  refine ⟨a, b, ha, hb, hq₂, ?_⟩
  obtain ⟨z, hz⟩ := hN.1.exists_norm_eq_two_mul ⟨q, hq⟩
  rw [norm_def, hN.2.1, ← norm_def] at hz
  exact even_mul_of_norm_orthogonalSum_eq_two_mul hYe hq₂ ha hb hz

/-- **The even unimodular neighbour through a vector with `b` even is `U ⊕ Y`.** If a lattice `N`
as in `IsEvenOverlatticeOfEvenSublattice`, for `Y` even and unimodular, contains a vector
`p ∉ W ⊕ Y` whose plane coordinate `b = 2x₁` is even, then `N = U ⊕ Y`. -/
private theorem IsEvenOverlatticeOfEvenSublattice.eq_hyperbolicPlane_orthogonalSum
    {Y : IntegralLattice V} (hY : Y.IsUnimodular) (hYe : Y.IsEven)
    {N : IntegralLattice ((Fin 2 → ℚ) × V)} (hN : IsEvenOverlatticeOfEvenSublattice Y N)
    {p : (Fin 2 → ℚ) × V} (hp : p ∈ N.carrier) (hpJ : p ∉ (oddPlane.orthogonalSum Y).carrier)
    {k : ℤ} (hk : p.1 1 = k) :
    N = hyperbolicPlane.orthogonalSum Y := by
  obtain ⟨ap, bp, hap, hbp, hp₂, -⟩ := hN.exists_coord hY hYe hp
  have hbp' : bp = 2 * k := by
    have : (bp : ℚ) = 2 * k := by rw [← hbp, hk]
    exact_mod_cast this
  have hap' : Odd ap := by
    refine Int.not_even_iff_odd.mp fun h ↦ hpJ ?_
    rw [orthogonalSum_carrier]
    refine Submodule.mem_prod.mpr ⟨?_, hp₂⟩
    exact (mem_oddPlane_carrier_iff _).mpr ⟨ap, bp, hap, hbp, h.add ⟨k, by omega⟩⟩
  have hform : N.form = (hyperbolicPlane.orthogonalSum Y).form := by
    rw [hN.2.1, orthogonalSum_form, orthogonalSum_form, oddPlane_form]
  -- A vector of `U ⊕ Y` is an even vector of `W ⊕ Y`, or one plus `p`.
  have hle : (hyperbolicPlane.orthogonalSum Y).carrier ≤ N.carrier := fun x hx ↦ by
    rw [orthogonalSum_carrier, Submodule.mem_prod] at hx
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨c, hc⟩ := (mem_hyperbolicPlane_carrier_iff _).mp hx₁ 0
    obtain ⟨d, hd⟩ := (mem_hyperbolicPlane_carrier_iff _).mp hx₁ 1
    rcases Int.even_or_odd c with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hN.mem hYe (s := s) (t := d) (by rw [← hc, hs]; push_cast; ring) hd.symm hx₂
    · obtain ⟨t, ht⟩ := hap'
      have hmem : x - p ∈ N.carrier := hN.mem hYe (s := s - t) (t := d - k)
        (by simp only [Pi.sub_apply]; rw [← hc, hap, hs, ht]; push_cast; ring)
        (by simp only [Pi.sub_apply]; rw [← hd, hk]; push_cast; ring)
        (Y.carrier.sub_mem hx₂ hp₂)
      simpa using N.carrier.add_mem hmem hp
  -- `N` is integral and contains the unimodular lattice `U ⊕ Y`, so it lies in its dual.
  have hdual := (N.toIntermediateCarrier hform hle).property.2
  rw [coe_toIntermediateCarrier] at hdual
  refine IntegralLattice.ext (le_antisymm ?_ hle) hform
  exact hdual.trans
    ((isUnimodular_iff_dualCarrier_le _).mp
      ((isUnimodular_orthogonalSum_iff _ _).mpr ⟨isUnimodular_hyperbolicPlane, hY⟩))

/-- For `Y` even, the image of `U ⊕ Y` under an isometry `W ⊕ Y ≅ W ⊕ Y'` is an even lattice with
the form of `W ⊕ Y'` containing the even sublattice of `W ⊕ Y'`. -/
private theorem isEvenOverlatticeOfEvenSublattice_transport {Y : IntegralLattice V}
    {Y' : IntegralLattice W} (hY : Y.IsEven)
    (φ : Isometry (oddPlane.orthogonalSum Y) (oddPlane.orthogonalSum Y')) :
    IsEvenOverlatticeOfEvenSublattice Y'
      ((hyperbolicPlane.orthogonalSum Y).transport φ.toLinearEquiv) := by
  have hform : (hyperbolicPlane.orthogonalSum Y).form = (oddPlane.orthogonalSum Y).form := by
    rw [orthogonalSum_form, orthogonalSum_form, oddPlane_form]
  refine ⟨((hyperbolicPlane.orthogonalSum Y).transportIsometry _).isEven_iff.mp
    ((isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, hY⟩), ?_, fun x hx ↦ ?_⟩
  · rw [transport_form, hform, ← transport_form, φ.transport_eq]
  · have hxJ := evenSublattice_carrier_le _ hx
    have he := (mem_evenSublattice_carrier_iff _ (φ.symm.carrierEquiv ⟨x, hxJ⟩)).mpr <| by
      rw [Isometry.integralNorm_carrierEquiv]
      exact (mem_evenSublattice_carrier_iff _ ⟨x, hxJ⟩).mp hx
    rw [Isometry.coe_carrierEquiv_apply] at he
    rw [transport_carrier]
    exact Submodule.mem_map.mpr ⟨_, evenSublattice_carrier_le_hyperbolicPlane_orthogonalSum hY he,
      by simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
        Isometry.coe_toLinearEquiv, Isometry.apply_symm_apply]⟩

/-- **The neighbour step.** If `W ⊕ Y` and `W ⊕ Y'` are isometric, for `Y` and `Y'` even and `Y'`
unimodular, then so are `U ⊕ Y` and `U ⊕ Y'`. -/
private theorem nonempty_isometry_hyperbolicPlane_orthogonalSum {Y : IntegralLattice V}
    {Y' : IntegralLattice W} (hY : Y.IsEven) (hY' : Y'.IsUnimodular) (hY'e : Y'.IsEven)
    (φ : Isometry (oddPlane.orthogonalSum Y) (oddPlane.orthogonalSum Y')) :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum Y) (hyperbolicPlane.orthogonalSum Y')) := by
  -- The image of `U ⊕ Y` under `φ` is an even neighbour of `W ⊕ Y'`, hence `U ⊕ Y'` or its image
  -- under the swap of `W`. The vector `u = ((1, 0), 0)` lies in `U ⊕ Y` but not in `W ⊕ Y`.
  set u : (Fin 2 → ℚ) × V := (![1, 0], 0)
  have hu : u ∈ (hyperbolicPlane.orthogonalSum Y).carrier := by
    rw [orthogonalSum_carrier]
    refine Submodule.mem_prod.mpr ⟨(mem_hyperbolicPlane_carrier_iff _).mpr fun i ↦ ?_,
      Y.carrier.zero_mem⟩
    fin_cases i
    exacts [⟨1, by simp [u]⟩, ⟨0, by simp [u]⟩]
  have hnu : u ∉ (oddPlane.orthogonalSum Y).carrier := by
    rw [orthogonalSum_carrier, Submodule.mem_prod, mem_oddPlane_carrier_iff]
    rintro ⟨⟨a, b, ha, hb, hab⟩, -⟩
    have ha' : a = 1 := by exact_mod_cast (show (1 : ℚ) = a by simpa [u] using ha).symm
    have hb' : b = 0 := by exact_mod_cast (show (0 : ℚ) = b by simpa [u] using hb).symm
    subst ha' hb'
    exact absurd hab (by decide)
  -- For any isometry `ψ`, the image of `U ⊕ Y` is `U ⊕ Y'` once `(ψ u)₁` is integral.
  have hmem : ∀ ψ : Isometry (oddPlane.orthogonalSum Y) (oddPlane.orthogonalSum Y'),
      ψ u ∈ ((hyperbolicPlane.orthogonalSum Y).transport ψ.toLinearEquiv).carrier := fun ψ ↦ by
    rw [transport_carrier]
    exact Submodule.mem_map.mpr ⟨u, hu, by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
        Isometry.coe_toLinearEquiv]⟩
  have key : ∀ ψ : Isometry (oddPlane.orthogonalSum Y) (oddPlane.orthogonalSum Y'), ∀ k : ℤ,
      (ψ u).1 1 = k →
        Nonempty (Isometry (hyperbolicPlane.orthogonalSum Y) (hyperbolicPlane.orthogonalSum Y')) :=
    fun ψ k hk ↦ ⟨(transportIsometry _ _).trans <| Isometry.ofEq <|
      (isEvenOverlatticeOfEvenSublattice_transport hY ψ).eq_hyperbolicPlane_orthogonalSum hY'
        hY'e (hmem ψ) (by rwa [ψ.apply_mem_carrier_iff]) hk⟩
  obtain ⟨a, b, ha, hb, -, hab⟩ :=
    (isEvenOverlatticeOfEvenSublattice_transport hY φ).exists_coord hY' hY'e (hmem φ)
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | hb'
  · exact key φ k (by push_cast at hb; linarith)
  · -- Otherwise `a` is even, and composing with the swap of `W` exchanges `a` and `b`.
    obtain ⟨s, hs⟩ := (Int.even_mul.mp hab).resolve_right (Int.not_even_iff_odd.mpr hb')
    refine key (φ.trans (oddPlaneSwap.orthogonalSum (Isometry.refl Y'))) s ?_
    simp only [Isometry.trans_apply, Isometry.orthogonalSum_apply, oddPlaneSwap_apply]
    simp [ha, hs]

end Even

/-- **Even indefinite unimodular lattices are classified by their signature.** Two even
unimodular lattices with equal signatures, one of them indefinite, are isometric. -/
theorem nonempty_isometry_of_isUnimodular_of_isEven_of_isIndefinite {L : IntegralLattice V}
    {M : IntegralLattice W} (hL : L.IsUnimodular) (hM : M.IsUnimodular) (hLe : L.IsEven)
    (hMe : M.IsEven) (hind : L.IsIndefinite) (hsig : L.signature = M.signature) :
    Nonempty (Isometry L M) := by
  have hind' := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have hsig' := hsig
  simp only [signature, Prod.mk.injEq] at hsig'
  have hMind : M.IsIndefinite :=
    M.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mpr ⟨hsig'.1 ▸ hind'.1, hsig'.2.2 ▸ hind'.2⟩
  -- Both lattices split as `U ⊕ Y` with `Y` even and unimodular.
  obtain ⟨S, hSe, hSu, ⟨e⟩⟩ :=
    hL.exists_isometry_hyperbolicPlane_orthogonalSum hLe (hL.not_anisotropic_norm hind)
  obtain ⟨T, hTe, hTu, ⟨f⟩⟩ :=
    hM.exists_isometry_hyperbolicPlane_orthogonalSum hMe (hM.not_anisotropic_norm hMind)
  -- Replacing `U` by `W` gives odd indefinite unimodular lattices of equal signatures.
  have hW := oddPlane_signature
  simp only [signature, Prod.mk.injEq] at hW
  obtain ⟨φ⟩ := nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite
    ((isUnimodular_orthogonalSum_iff _ _).mpr ⟨isUnimodular_oddPlane, hSu⟩)
    ((isUnimodular_orthogonalSum_iff _ _).mpr ⟨isUnimodular_oddPlane, hTu⟩)
    (by simp [not_isEven_oddPlane]) (by simp [not_isEven_oddPlane])
    ((isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mpr ⟨by simp [hW.1], by simp [hW.2.2]⟩)
    (by simpa only [signature_orthogonalSum, Prod.mk.injEq, Nat.add_left_cancel_iff] using
      e.signature_eq.trans (hsig.trans f.signature_eq.symm))
  obtain ⟨g⟩ := nonempty_isometry_hyperbolicPlane_orthogonalSum hSe hTu hTe φ
  exact ⟨e.symm.trans (g.trans f)⟩

end TauCeti.IntegralLattice
