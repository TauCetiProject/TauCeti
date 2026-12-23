/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Multiple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Tensor
import TauCeti.Data.Rat.NumDenDvd

/-!
# Standard blocks and their tensor products in terms of blocks with coprime parameters

Let `L` be a field with an automorphism `σ : L ≃ₐ[E] L` fixing a nonzero `π ∈ L`. For a rational
number `q`, write `D_q = D(q.num, q.den)` for the standard block of slope `q` with coprime
parameters. This file decomposes `D(s, r)` into copies of `D_(s / r)`, and `D_a ⊗ D_b` into copies
of `D_(a + b)`.

Both decompositions need one input on the pair `(L, σ)`: an invertible `g × g` matrix `B` over `L`
with `B (m + 1) j = σ ^ r (B m j)`, indices `m` taken modulo `g`, for the number `g` and the
denominator `r` that occur (see `TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix`). The
isomorphisms are used for two pairs `(L, σ)` that have such matrices:

* `L = k((X))` with `k` algebraically closed of characteristic `p`, where `σ` raises each
  coefficient to the power `p ^ f` for some `f > 0`; the matrix comes from Lang's theorem
  (`TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic`);
* `L` the completion of the maximal unramified extension of a nonarchimedean local field `E`, where
  `σ` is the arithmetic Frobenius over `E`; the matrix is the Vandermonde matrix of the conjugates
  of a root of unity (`TauCeti.Algebra.Category.FiniteIsocrystal.MaxUnramifiedCompletion`).

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockReducedPiIsoOfMatrix`: the isomorphism from `r / q.den`
  copies of `D_q` to `D(s, r)`, for `q = s / r`.
* `TauCeti.FiniteIsocrystal.standardBlockTensorReducedIsoOfMatrix`: the isomorphism from
  `a.den * b.den / (a + b).den` copies of `D_(a + b)` to `D_a ⊗ D_b`.

## Main results

* `TauCeti.FiniteIsocrystal.standardBlockReducedPiIsoOfMatrix_hom_hom_single_single_zero` and
  `TauCeti.FiniteIsocrystal.standardBlockTensorReducedIsoOfMatrix_hom_hom_single_single_zero`: the
  images of the generators `e_0` of the summands under these isomorphisms, in terms of `B`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), §4.1.
-/

public section

open CategoryTheory
open scoped Fin.NatCast MonoidalCategory TensorProduct

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0}

/-! ### Blocks with coprime parameters -/

/-- An equality of standard blocks with equal parameters preserves the standard basis. -/
private theorem eqToIso_hom_hom_single {s s' : ℤ} {r r' : ℕ} (hs : s = s') (hr : r = r')
    (h : standardBlock σ hπ s r = standardBlock σ hπ s' r') (k : Fin r) :
    (eqToIso h).hom.hom (Pi.single k 1 : Fin r → L) =
      (Pi.single (Fin.cast hr k) 1 : Fin r' → L) := by
  subst hs hr
  simp

/-- **Reduction to a block with coprime parameters.** Let `σ` fix `π ≠ 0`, let `r > 0` and
`q = s / r`. Given an invertible matrix `B` of size `r / q.den` with
`B (m + 1) j = σ ^ q.den (B m j)`, indices `m` taken modulo `r / q.den`, the block `D(s, r)` is the
direct sum of `r / q.den` copies of `D(q.num, q.den)`, whose parameters are coprime
(`Rat.reduced`). The image of `e_0` in the `j`-th summand is given by
`standardBlockReducedPiIsoOfMatrix_hom_hom_single_single_zero`. -/
noncomputable def standardBlockReducedPiIsoOfMatrix (hσπ : σ π = π) {s : ℤ} {r : ℕ} [NeZero r]
    {q : ℚ} (hq : q = s / r) (B : Matrix (Fin (r / q.den)) (Fin (r / q.den)) L) (hB : IsUnit B)
    (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ q.den) (B m j)) :
    pi (fun _ : Fin (r / q.den) => standardBlock σ hπ q.num q.den) ≅ standardBlock σ hπ s r :=
  haveI : NeZero q.den := ⟨q.den_ne_zero⟩
  -- `r / q.den * q.num = s` and `r / q.den * q.den = r`.
  standardBlockPiIsoOfMatrix hσπ B hB hBσ ≪≫ eqToIso (by
    subst hq
    rw [Rat.natCast_div_den_mul_num s (NeZero.ne r), Nat.div_mul_cancel
      ((Rat.den_dvd_iff_exists_eq_intCast_div (NeZero.ne r)).2 ⟨s, rfl⟩)])

/-- For `q = s / r`, the isomorphism `standardBlockReducedPiIsoOfMatrix` sends `e_0` in the `j`-th
summand `D(q.num, q.den)` to `∑_m (π ^ (-(q.num m)) * B m j) • e_(q.den m)` in `D(s, r)`. -/
theorem standardBlockReducedPiIsoOfMatrix_hom_hom_single_single_zero (hσπ : σ π = π) {s : ℤ}
    {r : ℕ} [NeZero r] {q : ℚ} (hq : q = s / r) (B : Matrix (Fin (r / q.den)) (Fin (r / q.den)) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ q.den) (B m j))
    (j : Fin (r / q.den)) :
    haveI : NeZero q.den := ⟨q.den_ne_zero⟩
    (standardBlockReducedPiIsoOfMatrix (hπ := hπ) hσπ hq B hB hBσ).hom.hom
        (Pi.single j (Pi.single 0 1)) =
      ∑ m : Fin (r / q.den), (π ^ (-(q.num * (m : ℕ))) * B m j) •
        (Pi.single ((q.den * m : ℕ) : Fin r) 1 : Fin r → L) := by
  have : NeZero q.den := ⟨q.den_ne_zero⟩
  have hs : ((r / q.den : ℕ) : ℤ) * q.num = s := by
    subst hq
    exact Rat.natCast_div_den_mul_num s (NeZero.ne r)
  have hr : r / q.den * q.den = r :=
    Nat.div_mul_cancel ((Rat.den_dvd_iff_exists_eq_intCast_div (NeZero.ne r)).2 ⟨s, hq⟩)
  have hidx (m : Fin (r / q.den)) :
      Fin.cast hr (finProdFinEquiv (m, 0)) = ((q.den * m : ℕ) : Fin r) := by
    have hlt : q.den * (m : ℕ) < r :=
      (Nat.mul_lt_mul_of_pos_left m.isLt q.den_pos).trans_le (Nat.mul_div_le r q.den)
    ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt]
    simp [finProdFinEquiv]
  rw [standardBlockReducedPiIsoOfMatrix, Iso.trans_hom, hom_comp, LinearMap.comp_apply,
    standardBlockPiIsoOfMatrix_hom_hom_single_single_zero, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, eqToIso_hom_hom_single hs hr, hidx]

/-! ### Regrouping of direct sums -/

section Regroup

variable (D : FiniteIsocrystal.{u} σ) {D' : FiniteIsocrystal.{u} σ} {n g k : ℕ}

/-- The direct sum of `g * k` copies of `D` as the direct sum of `g` groups of `k` copies. The
summand `j` is the summand `j % k` of the group `j / k`. -/
private def piIsoPiPi (hn : n = g * k) :
    pi (fun _ : Fin n => D) ≅ pi (fun _ : Fin g => pi fun _ : Fin k => D) :=
  isoMk ((LinearEquiv.funCongrLeft L D (finProdFinEquiv.trans (finCongr hn.symm))).trans
    (LinearEquiv.curry L D (Fin g) (Fin k))) fun x => by
      funext i j
      let y (i : Fin g) (j : Fin k) : D := x (Fin.cast hn.symm (finProdFinEquiv (i, j)))
      -- Both sides are `Φ (y i j)`.
      have h := congrArg (fun z : Fin k → D => z j)
        (piFrobenius_apply (fun _ : Fin g => pi fun _ : Fin k => D) y i)
      exact (piFrobenius_apply (fun _ : Fin n => D) x _).trans
        (h.trans (piFrobenius_apply (fun _ : Fin k => D) (y i) j)).symm

private theorem piIsoPiPi_hom_hom_single (hn : n = g * k) (j : Fin n) (x : D) :
    (piIsoPiPi D hn).hom.hom (Pi.single j x) =
      Pi.single (Fin.cast hn j).divNat (Pi.single (Fin.cast hn j).modNat x : Fin k → D) := by
  subst hn
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h := finProdFinEquiv.symm_apply_apply (i, l)
  have hi : (finProdFinEquiv (i, l)).divNat = i := congrArg Prod.fst h
  have hl : (finProdFinEquiv (i, l)).modNat = l := congrArg Prod.snd h
  rw [Fin.cast_eq_self, hi, hl, piIsoPiPi, isoMk_hom_hom]
  funext i' l'
  change (Pi.single (finProdFinEquiv (i, l)) x : Fin (g * k) → D) (finProdFinEquiv (i', l')) = _
  rcases eq_or_ne i' i with rfl | hi'
  · rcases eq_or_ne l' l with rfl | hl'
    · simp
    · simp [hl']
  · simp [hi']

variable {D}

/-- The direct sum of `g` copies of an isomorphism. -/
private noncomputable def piMapIso (g : ℕ) (R : D ≅ D') :
    pi (fun _ : Fin g => D) ≅ pi (fun _ : Fin g => D') :=
  (biproductIsoPi _).symm ≪≫ Limits.biproduct.mapIso (fun _ => R) ≪≫ biproductIsoPi _

private theorem piMapIso_hom_hom_single (R : D ≅ D') (i : Fin g) (x : D) :
    (piMapIso g R).hom.hom (Pi.single i x) = Pi.single i (R.hom.hom x) := by
  have h : piι (fun _ : Fin g => D) i ≫ (piMapIso g R).hom =
      R.hom ≫ piι (fun _ : Fin g => D') i := by
    simp [piMapIso]
  simpa using congrArg (fun f => f.hom x) h

end Regroup

/-! ### Tensor products of blocks with coprime parameters -/

/-- The summand `D(t, lcm)` of `standardBlockTensorIso` has slope `t / lcm = a + b`. -/
private theorem add_eq_div_lcm (a b : ℚ) :
    a + b = ((a.num * (a.den.lcm b.den / a.den : ℕ) +
      b.num * (a.den.lcm b.den / b.den : ℕ) : ℤ) : ℚ) / (a.den.lcm b.den : ℕ) := by
  have hlcm : a.den.lcm b.den ≠ 0 := Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero
  rw [Int.cast_add, add_div, Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_left _ _) hlcm,
    Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_right _ _) hlcm]

private theorem den_mul_den_div_den_add (a b : ℚ) :
    a.den * b.den / (a + b).den = a.den.gcd b.den * (a.den.lcm b.den / (a + b).den) := by
  rw [← Nat.gcd_mul_lcm a.den b.den, Nat.mul_div_assoc _ (Rat.add_den_dvd_lcm a b)]

/-- **Tensor products of standard blocks with coprime parameters.** Let `σ` fix `π ≠ 0`, and for a
rational `a` write `D_a = D(a.num, a.den)`, the block of slope `a` with coprime parameters. Given an
invertible matrix `B` of size `g = lcm(a.den, b.den) / (a + b).den` with
`B (m + 1) j = σ ^ (a + b).den (B m j)`, indices `m` taken modulo `g`, the tensor product
`D_a ⊗ D_b` is the direct sum of `a.den * b.den / (a + b).den` copies of `D_(a + b)`. The image of
`e_0` in the `j`-th summand is given by
`standardBlockTensorReducedIsoOfMatrix_hom_hom_single_single_zero`. -/
noncomputable def standardBlockTensorReducedIsoOfMatrix (hσπ : σ π = π) {a b : ℚ}
    (B : Matrix (Fin (a.den.lcm b.den / (a + b).den)) (Fin (a.den.lcm b.den / (a + b).den)) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ (a + b).den) (B m j)) :
    pi (fun _ : Fin (a.den * b.den / (a + b).den) =>
        standardBlock σ hπ (a + b).num (a + b).den) ≅
      standardBlock σ hπ a.num a.den ⊗ standardBlock σ hπ b.num b.den :=
  haveI : NeZero a.den := ⟨a.den_ne_zero⟩
  haveI : NeZero b.den := ⟨b.den_ne_zero⟩
  haveI : NeZero (a.den.lcm b.den) := ⟨Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero⟩
  -- `a.den * b.den / (a + b).den = gcd * (lcm / (a + b).den)`; regroup the summands into `gcd`
  -- groups of `lcm / (a + b).den`, and each group is `D(t, lcm)`.
  piIsoPiPi _ (den_mul_den_div_den_add a b) ≪≫
    piMapIso _ (standardBlockReducedPiIsoOfMatrix hσπ (add_eq_div_lcm a b) B hB hBσ) ≪≫
    standardBlockTensorIso hπ hσπ a.num b.num a.den b.den

/-- Let `h = (a + b).den` and `g = lcm(a.den, b.den) / h`. The isomorphism
`standardBlockTensorReducedIsoOfMatrix` sends `e_0` in the `j`-th summand `D_(a + b)` to
`∑_m (π ^ (-((a + b).num m)) * B m (j % g)) • Φ ^ (h m) (e_0 ⊗ e_(j / g))` in `D_a ⊗ D_b`, where
`Φ ^ k (e_0 ⊗ e_i)` is
`π ^ (a.num * (k / a.den)) e_(k mod a.den) ⊗ π ^ (b.num * ((k + i) / b.den)) e_((k + i) mod b.den)`,
as in `standardBlockTensorIso_hom_hom_single`. -/
theorem standardBlockTensorReducedIsoOfMatrix_hom_hom_single_single_zero (hσπ : σ π = π) {a b : ℚ}
    (B : Matrix (Fin (a.den.lcm b.den / (a + b).den)) (Fin (a.den.lcm b.den / (a + b).den)) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ (a + b).den) (B m j))
    (j : Fin (a.den * b.den / (a + b).den)) :
    haveI : NeZero a.den := ⟨a.den_ne_zero⟩
    haveI : NeZero b.den := ⟨b.den_ne_zero⟩
    haveI : NeZero (a + b).den := ⟨(a + b).den_ne_zero⟩
    (standardBlockTensorReducedIsoOfMatrix (hπ := hπ) hσπ B hB hBσ).hom.hom
        (Pi.single j (Pi.single 0 1)) =
      ∑ m : Fin (a.den.lcm b.den / (a + b).den),
        haveI := m.neZero
        (π ^ (-((a + b).num * (m : ℕ))) * B m ((j : ℕ) : Fin _)) •
          ((Pi.single (((a + b).den * m : ℕ) : Fin a.den)
              (π ^ (a.num * ((a + b).den * m / a.den : ℕ))) : Fin a.den → L) ⊗ₜ[L]
            (Pi.single (((a + b).den * m + j / (a.den.lcm b.den / (a + b).den) : ℕ) : Fin b.den)
              (π ^ (b.num *
                (((a + b).den * m + j / (a.den.lcm b.den / (a + b).den)) / b.den : ℕ))) :
              Fin b.den → L)) := by
  have : NeZero a.den := ⟨a.den_ne_zero⟩
  have : NeZero b.den := ⟨b.den_ne_zero⟩
  have : NeZero (a.den.lcm b.den) := ⟨Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero⟩
  set i := (Fin.cast (den_mul_den_div_den_add a b) j).divNat with hi
  have hι (y : Fin (a.den.lcm b.den) → L) :
      (standardBlockTensorIso hπ hσπ a.num b.num a.den b.den).hom.hom (Pi.single i y) =
        (piι (fun _ => standardBlock σ hπ _ _) i ≫
          (standardBlockTensorIso hπ hσπ a.num b.num a.den b.den).hom).hom y := by
    simp
  simp only [standardBlockTensorReducedIsoOfMatrix, Iso.trans_hom, hom_comp, LinearMap.comp_apply]
  rw [piIsoPiPi_hom_hom_single, piMapIso_hom_hom_single,
    standardBlockReducedPiIsoOfMatrix_hom_hom_single_single_zero, ← hi, hι, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := m.neZero
  have hlt : (a + b).den * (m : ℕ) < a.den.lcm b.den :=
    (Nat.mul_lt_mul_of_pos_left m.isLt (a + b).den_pos).trans_le (Nat.mul_div_le _ _)
  have hj : (Fin.cast (den_mul_den_div_den_add a b) j).modNat = ((j : ℕ) : Fin _) :=
    Fin.ext (by rw [Fin.val_natCast]; rfl)
  have hi' : (i : ℕ) = j / (a.den.lcm b.den / (a + b).den) := rfl
  rw [map_smul, ← hι, standardBlockTensorIso_hom_hom_single, Fin.val_natCast,
    Nat.mod_eq_of_lt hlt, hi', hj]

end TauCeti.FiniteIsocrystal
