/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.RingTheory.Isocrystal.EqualCharacteristic

/-!
# Categorical Dieudonné–Manin classification

This file packages the equal-characteristic Dieudonné–Manin theorem in the abelian category
`TauCeti.FiniteIsocrystal σ`:
* `TauCeti.FiniteIsocrystal.standardBlock`: the standard Frobenius block `D(s, r)` as a finite
  isocrystal over `(L, σ)`.
* `TauCeti.FiniteIsocrystal.simple_standardBlock`: when `σ` fixes `π ≠ 0` and preserves a
  discrete valuation with `v π = exp (±1)`, every coprime standard block `D(s, r)` (`r > 0`) is a
  simple object of `FiniteIsocrystal σ`.
* `TauCeti.FiniteIsocrystal.hom_eq_zero_of_slope_ne`: morphisms between standard blocks of distinct
  slopes vanish.
* `TauCeti.FiniteIsocrystal.isoPiStandardBlock`: any `TauCeti.CyclicSlopeDecomposition` exhibits
  `D` as isomorphic to a finite direct sum `TauCeti.FiniteIsocrystal.pi` of standard blocks.
* `TauCeti.FiniteIsocrystal.exists_iso_pi_standardBlock_equalChar`: over `k((X))` with `k`
  algebraically closed of characteristic `p` and `σ = coefficientFrobenius p f` (`f > 0`), every
  finite isocrystal is isomorphic to a finite direct sum of simple coprime standard blocks;
  uniqueness of the multiset of slopes is given by `TauCeti.FiniteIsocrystal.slopes_eq_of_iso_pi`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Proposition 8.2.6.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), Theorem 4.5.7.
-/

public section

open CategoryTheory Limits
open scoped LaurentSeries

universe u

namespace TauCeti.FiniteIsocrystal

section StandardBlock

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L]
  (σ : L ≃ₐ[E] L) (π : L) (hπ : π ≠ 0)

/-- The standard Frobenius block `D(s, r)` as a finite isocrystal over `(L, σ)`. -/
abbrev standardBlock (s : ℤ) (r : ℕ) : FiniteIsocrystal.{u} σ :=
  of σ (Fin r → L) (standardBlockFrobenius σ.toRingEquiv π s r)
    (standardBlockFrobenius_bijective hπ)

/-- **Simplicity of coprime standard blocks.** Suppose `σ` fixes `π ≠ 0` and preserves a
discrete valuation `v : Valuation L (WithZero (Multiplicative ℤ))` with `v π = exp (±1)`.
If `r > 0` and `s` is coprime to `r`, then `standardBlock σ π hπ s r` is a simple object in
`FiniteIsocrystal σ`. -/
theorem simple_standardBlock {s : ℤ} {r : ℕ} (hr : 0 < r) (hcop : s.natAbs.Coprime r)
    (hσπ : σ π = π) {v : Valuation L (WithZero (Multiplicative ℤ))}
    (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1) ∨ v π = WithZero.exp 1) :
    Simple (standardBlock σ π hπ s r) := by
  refine ⟨fun {Y} g _ => ?_⟩
  rw [isIso_iff_bijective]
  constructor
  · intro hbij hg0
    have hzero : g.hom = 0 := by rw [hg0, hom_zero]
    obtain ⟨y, hy⟩ := hbij.2 (Pi.single ⟨0, hr⟩ (1 : L))
    rw [hzero, LinearMap.zero_apply] at hy
    exact one_ne_zero (congrFun hy ⟨0, hr⟩).symm
  · intro hg0
    refine ⟨(mono_iff_injective g).mp inferInstance, ?_⟩
    rcases standardBlockFrobenius_eq_bot_or_eq_top hr hcop hπ hσπ hv hvπ
        (fun _ => frobenius_mem_range g) with hbot | htop
    · exact absurd (hom_ext (LinearMap.range_eq_bot.mp hbot)) hg0
    · exact LinearMap.range_eq_top.mp htop

/-- Morphisms between standard blocks of different slopes vanish when `σ` fixes `π ≠ 0` and
preserves a valuation `v` with `v π ≠ 1`. -/
theorem hom_eq_zero_of_slope_ne {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    {s s' : ℤ} {r r' : ℕ} (hslope : (s : ℚ) / r ≠ (s' : ℚ) / r')
    (f : standardBlock σ π hπ s r ⟶ standardBlock σ π hπ s' r') : f = 0 :=
  hom_ext (eq_zero_of_intertwines_standardBlock hv hπ hvπ hσπ hslope f.hom_frobenius)

end StandardBlock

section CyclicSlope

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L]
  {σ : L ≃ₐ[E] L}

/-- A `CyclicSlopeDecomposition` of `D.frobenius` with parameter `π ≠ 0` gives an isomorphism in
`FiniteIsocrystal σ` between `D` and the direct sum `pi` of its standard blocks. -/
noncomputable def isoPiStandardBlock (D : FiniteIsocrystal.{u} σ) (π : L) (hπ : π ≠ 0)
    (C : CyclicSlopeDecomposition D.frobenius π) :
    D ≅ pi fun i : Fin C.blocks => standardBlock σ π hπ (C.exponent i) (C.rank i) := by
  let e : D ≃ₗ[L] (∀ i : Fin C.blocks, Fin (C.rank i) → L) :=
    { toFun := fun x i => C.blockProj i x
      invFun := fun y => ∑ i : Fin C.blocks, C.blockIncl i (y i)
      map_add' := fun x₁ x₂ => funext fun i => map_add (C.blockProj i) x₁ x₂
      map_smul' := fun c x => funext fun i => by
        rw [Pi.smul_apply, map_smul, RingHom.id_apply]
      left_inv := fun x => by
        have hterm : ∀ i : Fin C.blocks, C.blockIncl i (C.blockProj i x) =
            ∑ j : Fin (C.rank i), C.basis.repr x ⟨i, j⟩ • C.basis ⟨i, j⟩ := fun i => by
          conv_lhs => rw [← (Pi.basisFun L (Fin (C.rank i))).sum_repr (C.blockProj i x)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply,
            CyclicSlopeDecomposition.blockIncl_single, CyclicSlopeDecomposition.blockProj_apply]
        simp_rw [hterm]
        have hsig : ∑ i : Fin C.blocks, ∑ j : Fin (C.rank i),
            C.basis.repr x ⟨i, j⟩ • C.basis ⟨i, j⟩ =
            ∑ p : (Σ i : Fin C.blocks, Fin (C.rank i)), C.basis.repr x p • C.basis p :=
          (Fintype.sum_sigma (fun p : Σ i : Fin C.blocks, Fin (C.rank i) =>
            C.basis.repr x p • C.basis p)).symm
        rw [hsig]
        exact C.basis.sum_repr x
      right_inv := fun y => by
        ext i j
        have hterm : ∀ k : Fin C.blocks, C.blockIncl k (y k) =
            ∑ l : Fin (C.rank k), y k l • C.basis ⟨k, l⟩ := fun k => by
          conv_lhs => rw [← (Pi.basisFun L (Fin (C.rank k))).sum_repr (y k)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply,
            CyclicSlopeDecomposition.blockIncl_single]
        have hcoord : ∀ (k : Fin C.blocks) (l : Fin (C.rank k)),
            C.blockProj i (C.basis ⟨k, l⟩) j =
              if (⟨k, l⟩ : Σ a, Fin (C.rank a)) = ⟨i, j⟩ then (1 : L) else 0 :=
          fun k l => by
            rw [CyclicSlopeDecomposition.blockProj_apply, C.basis.repr_self, Finsupp.single_apply]
        simp_rw [hterm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoord]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl
            simp [hl]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · intro k _ hk
          refine Finset.sum_eq_zero fun l _ => ?_
          have hne : (⟨k, l⟩ : Σ a, Fin (C.rank a)) ≠ ⟨i, j⟩ :=
            fun h => hk (congrArg Sigma.fst h)
          simp [hne]
        · intro hi
          exact absurd (Finset.mem_univ i) hi }
  -- Re-index `D.frobenius` from `(σ : L →+* L)` to `σ.toRingEquiv.toRingHom` for
  -- `blockProj_intertwines`.
  let Φ' : D →ₛₗ[σ.toRingEquiv.toRingHom] D :=
    { toFun := D.frobenius
      map_add' := map_add D.frobenius
      map_smul' := fun c x => map_smulₛₗ D.frobenius c x }
  let C' : CyclicSlopeDecomposition Φ' π :=
    { blocks := C.blocks
      rank := C.rank
      exponent := C.exponent
      coprime := C.coprime
      basis := C.basis
      frobenius_basis := C.frobenius_basis }
  refine isoMk e fun x => funext fun i => ?_
  have h1 : e (D.frobenius x) i = C'.blockProj i (Φ' x) := by
    ext j
    simp only [e, C', Φ']
    rfl
  have h2 : (pi fun k => standardBlock σ π hπ (C.exponent k) (C.rank k)).frobenius (e x) i =
      standardBlockFrobenius σ.toRingEquiv π (C'.exponent i) (C'.rank i) (C'.blockProj i x) := by
    rw [piFrobenius_apply]
    ext j
    simp only [e, C']
    rfl
  rw [h1, h2]
  exact C'.blockProj_intertwines i x

/-- A `CyclicSlopeDecomposition` of `D.frobenius` with parameter `π ≠ 0` gives an isomorphism in
`FiniteIsocrystal σ` between `D` and the categorical biproduct `⨁` of its standard blocks. -/
noncomputable def isoBiproductStandardBlock (D : FiniteIsocrystal.{u} σ) (π : L) (hπ : π ≠ 0)
    (C : CyclicSlopeDecomposition D.frobenius π) :
    D ≅ ⨁ fun i : Fin C.blocks => standardBlock σ π hπ (C.exponent i) (C.rank i) :=
  (D.isoPiStandardBlock π hπ C).trans
    (biproductIsoPi fun i : Fin C.blocks => standardBlock σ π hπ (C.exponent i) (C.rank i)).symm

/-- Build a `CyclicSlopeDecomposition` on `D` from an isomorphism `D ≅ pi (standardBlock s_i r_i)`
with coprime block parameters `(s_i, r_i)`. -/
noncomputable def cyclicSlopeDecompositionOfIsoPi {D : FiniteIsocrystal.{u} σ} (π : L)
    (hπ : π ≠ 0) {n : ℕ} {s : Fin n → ℤ} {r : Fin n → ℕ+}
    (hcop : ∀ i, (s i).natAbs.Coprime (r i))
    (iso : D ≅ pi fun i => standardBlock σ π hπ (s i) (r i)) :
    CyclicSlopeDecomposition D.frobenius π :=
  let eIdx : ((Σ i : Fin n, Fin (r i)) → L) ≃ₗ[L] (∀ i : Fin n, Fin (r i) → L) :=
    { toFun := fun f i j => f ⟨i, j⟩
      invFun := fun g p => g p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let D_pi : FiniteIsocrystal.{u} σ := pi fun i => standardBlock σ π hπ (s i) (r i)
  let C_pi : CyclicSlopeDecomposition D_pi.frobenius π :=
    { blocks := n
      rank := r
      exponent := s
      coprime := hcop
      basis := (Pi.basisFun L (Σ i : Fin n, Fin (r i))).map eIdx
      frobenius_basis := fun i j => by
        ext i' j'
        have hΦ : ∀ x : ∀ k : Fin n, Fin (r k) → L,
            D_pi.frobenius x i' j' =
              standardBlockFrobenius σ.toRingEquiv π (s i') (r i') (x i') j' :=
          fun x => congrFun
            (piFrobenius_apply (fun k => standardBlock σ π hπ (s k) (r k)) x i') j'
        have hbas : ∀ (a : Fin n) (b : Fin (r a)) (k : Fin n) (l : Fin (r k)),
            ((Pi.basisFun L (Σ m, Fin (r m))).map eIdx ⟨a, b⟩) k l =
              if (⟨k, l⟩ : Σ m, Fin (r m)) = ⟨a, b⟩ then (1 : L) else 0 :=
          fun a b k l => by
            simp [eIdx, Pi.basisFun_apply, Pi.single_apply]
        have hsmul : ∀ (c : L) (x : D_pi) (k : Fin n) (l : Fin (r k)),
            (c • x) k l = c * x k l := fun _ _ _ _ => rfl
        rw [hΦ, standardBlockFrobenius_apply, hsmul, hbas, hbas]
        by_cases hi : i' = i
        · subst hi
          have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (k : Fin a),
              (finRotate a k).val = (finRotate b (Fin.cast h k)).val := by
            rintro a b _ _ rfl k; rfl
          have h0_iff : (finRotate (r i') j).val = 0 ↔ j.val + 1 = (r i' : ℕ) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (r i').ne_zero
            rw [hcast hm j, coe_finRotate]
            split_ifs with hlast
            · have hv := congrArg Fin.val hlast
              rw [Fin.val_cast, Fin.val_last] at hv
              simp [hm, hv]
            · have hv : (Fin.cast hm j).val ≠ (Fin.last m).val := fun h => hlast (Fin.ext h)
              rw [Fin.val_cast, Fin.val_last] at hv
              have := j.isLt
              simp [hm]
              omega
          by_cases hj : j' = finRotate (r i') j
          · subst hj
            rw [Equiv.symm_apply_apply]
            simp only [↓reduceIte, map_one, mul_one, h0_iff]
          · have hne1 :
                (⟨i', (finRotate (r i')).symm j'⟩ : Σ k, Fin (r k)) ≠ ⟨i', j⟩ := fun h =>
              hj ((Equiv.symm_apply_eq _).mp (eq_of_heq (Sigma.mk.inj h).2))
            have hne2 :
                (⟨i', j'⟩ : Σ k, Fin (r k)) ≠ ⟨i', finRotate (r i') j⟩ := fun h =>
              hj (eq_of_heq (Sigma.mk.inj h).2)
            rw [ite_eq_right hne1, ite_eq_right hne2, map_zero, mul_zero, mul_zero]
        · simp [hi] }
  let eInv : D_pi ≃ₗ[L] D :=
    LinearEquiv.ofBijective iso.inv.hom ((isIso_iff_bijective iso.inv).mp inferInstance)
  { blocks := n
    rank := r
    exponent := s
    coprime := hcop
    basis := C_pi.basis.map eInv
    frobenius_basis := fun i j => by
      simp only [Module.Basis.map_apply]
      have he : ∀ x : D_pi, eInv (D_pi.frobenius x) = D.frobenius (eInv x) :=
        iso.inv.hom_frobenius
      rw [← he, C_pi.frobenius_basis, map_smul] }

@[simp]
theorem slopes_cyclicSlopeDecompositionOfIsoPi {D : FiniteIsocrystal.{u} σ} (π : L)
    (hπ : π ≠ 0) {n : ℕ} {s : Fin n → ℤ} {r : Fin n → ℕ+}
    (hcop : ∀ i, (s i).natAbs.Coprime (r i))
    (iso : D ≅ pi fun i => standardBlock σ π hπ (s i) (r i)) :
    (cyclicSlopeDecompositionOfIsoPi π hπ hcop iso).slopes =
      ((List.ofFn fun i => (s i : ℚ) / (r i : ℕ) : List ℚ) : Multiset ℚ) := by
  rw [CyclicSlopeDecomposition.slopes_def]
  rfl

/-- Uniqueness of slopes for direct-sum decompositions into coprime standard blocks. -/
theorem slopes_eq_of_iso_pi {D : FiniteIsocrystal.{u} σ} (π : L) (hπ : π ≠ 0)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    {n₁ n₂ : ℕ} {s₁ : Fin n₁ → ℤ} {r₁ : Fin n₁ → ℕ+}
    {s₂ : Fin n₂ → ℤ} {r₂ : Fin n₂ → ℕ+}
    (hcop₁ : ∀ i, (s₁ i).natAbs.Coprime (r₁ i))
    (hcop₂ : ∀ i, (s₂ i).natAbs.Coprime (r₂ i))
    (iso₁ : D ≅ pi fun i => standardBlock σ π hπ (s₁ i) (r₁ i))
    (iso₂ : D ≅ pi fun i => standardBlock σ π hπ (s₂ i) (r₂ i)) :
    ((List.ofFn fun i => (s₁ i : ℚ) / (r₁ i : ℕ) : List ℚ) : Multiset ℚ) =
      ((List.ofFn fun i => (s₂ i : ℚ) / (r₂ i : ℕ) : List ℚ) : Multiset ℚ) := by
  rw [← slopes_cyclicSlopeDecompositionOfIsoPi π hπ hcop₁ iso₁,
    ← slopes_cyclicSlopeDecompositionOfIsoPi π hπ hcop₂ iso₂]
  let Φ' : D →ₛₗ[σ.toRingEquiv.toRingHom] D :=
    { toFun := D.frobenius
      map_add' := map_add D.frobenius
      map_smul' := fun c x => map_smulₛₗ D.frobenius c x }
  let toEquiv (C : CyclicSlopeDecomposition D.frobenius π) :
      CyclicSlopeDecomposition Φ' π :=
    { blocks := C.blocks
      rank := C.rank
      exponent := C.exponent
      coprime := C.coprime
      basis := C.basis
      frobenius_basis := C.frobenius_basis }
  have h := CyclicSlopeDecomposition.slopes_eq hv hπ hvπ hσπ
    (toEquiv (cyclicSlopeDecompositionOfIsoPi π hπ hcop₁ iso₁))
    (toEquiv (cyclicSlopeDecompositionOfIsoPi π hπ hcop₂ iso₂))
  rw [CyclicSlopeDecomposition.slopes_def (toEquiv _),
    CyclicSlopeDecomposition.slopes_def (toEquiv _)] at h
  rw [CyclicSlopeDecomposition.slopes_def (cyclicSlopeDecompositionOfIsoPi π hπ hcop₁ iso₁),
    CyclicSlopeDecomposition.slopes_def (cyclicSlopeDecompositionOfIsoPi π hπ hcop₂ iso₂)]
  exact h

end CyclicSlope

section EqualCharacteristic

/-- **Equal-characteristic Dieudonné–Manin classification (isocrystal form).** Every finite
isocrystal over `k((X))` with `k` algebraically closed of characteristic `p` and
`σ = coefficientFrobenius p f` (`f > 0`) admits a coprime cyclic slope decomposition, and the
multiset of slopes is uniquely determined. -/
theorem dieudonneManinEqualChar_of_isocrystal {p : ℕ} [Fact p.Prime] {f : ℕ}
    {k : Type*} [Field k] [CharP k p] [IsAlgClosed k]
    {E : Type*} [CommRing E] [Algebra E k⸨X⸩]
    {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩}
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (D : FiniteIsocrystal.{u} σ) :
    ∃ C : CyclicSlopeDecomposition D.frobenius (HahnSeries.single 1 1 : k⸨X⸩),
      ∀ C' : CyclicSlopeDecomposition D.frobenius (HahnSeries.single 1 1 : k⸨X⸩),
        C.slopes = C'.slopes := by
  let fPos : ℕ+ := ⟨f, hf⟩
  have hσ' : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p fPos := hσ
  let Φ' : D →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p fPos :
      k⸨X⸩ →+* k⸨X⸩)] D :=
    { toFun := D.frobenius
      map_add' := map_add D.frobenius
      map_smul' := fun c x => by
        rw [D.frobenius.map_smulₛₗ]
        congr 1
        exact RingEquiv.congr_fun hσ' c }
  obtain ⟨C', huniq⟩ := TauCeti.dieudonneManinEqualChar p fPos k D Φ' D.frobenius_bijective
  let toStd (A : CyclicSlopeDecomposition D.frobenius (HahnSeries.single 1 1 : k⸨X⸩)) :
      CyclicSlopeDecomposition Φ' (HahnSeries.single 1 1 : k⸨X⸩) :=
    { blocks := A.blocks
      rank := A.rank
      exponent := A.exponent
      coprime := A.coprime
      basis := A.basis
      frobenius_basis := A.frobenius_basis }
  let C_out : CyclicSlopeDecomposition D.frobenius (HahnSeries.single 1 1 : k⸨X⸩) :=
    { blocks := C'.blocks
      rank := C'.rank
      exponent := C'.exponent
      coprime := C'.coprime
      basis := C'.basis
      frobenius_basis := C'.frobenius_basis }
  refine ⟨C_out, fun A => ?_⟩
  have h := huniq (toStd A)
  rw [CyclicSlopeDecomposition.slopes_def C', CyclicSlopeDecomposition.slopes_def (toStd A)] at h
  rw [CyclicSlopeDecomposition.slopes_def C_out, CyclicSlopeDecomposition.slopes_def A]
  exact h

/-- **Equal-characteristic Dieudonné–Manin classification (categorical form).** Over `k((X))`
with `k` algebraically closed of characteristic `p` and `σ = coefficientFrobenius p f` (`f > 0`),
every finite isocrystal is isomorphic to a finite direct sum of simple coprime standard blocks
`D(s_i, r_i)`. See `TauCeti.FiniteIsocrystal.slopes_eq_of_iso_pi` for uniqueness of the multiset
of slopes `(s_i : ℚ) / r_i`. -/
theorem exists_iso_pi_standardBlock_equalChar {p : ℕ} [Fact p.Prime] {f : ℕ}
    {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    {E : Type*} [CommRing E] [Algebra E k⸨X⸩]
    {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩}
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (D : FiniteIsocrystal.{u} σ) :
    ∃ (n : ℕ) (s : Fin n → ℤ) (r : Fin n → ℕ+),
      (∀ i, (s i).natAbs.Coprime (r i)) ∧
      (∀ i, Simple (standardBlock σ (HahnSeries.single 1 1)
        (HahnSeries.single_ne_zero one_ne_zero) (s i) (r i))) ∧
      Nonempty (D ≅ pi fun i => standardBlock σ (HahnSeries.single 1 1)
        (HahnSeries.single_ne_zero one_ne_zero) (s i) (r i)) := by
  obtain ⟨C, _⟩ := dieudonneManinEqualChar_of_isocrystal hσ hf D
  have hX_ne : (HahnSeries.single 1 (1 : k) : k⸨X⸩) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hσX : σ (HahnSeries.single 1 (1 : k) : k⸨X⸩) = HahnSeries.single 1 1 := by
    have h1 : σ (HahnSeries.single 1 (1 : k) : k⸨X⸩) =
        LaurentSeries.coefficientFrobenius p f (HahnSeries.single 1 1) :=
      RingEquiv.congr_fun hσ _
    rw [h1, LaurentSeries.coefficientFrobenius_single, one_pow]
  have hv : ∀ x : k⸨X⸩, Valued.v (σ x) = Valued.v x := fun x => by
    have hx : σ x = LaurentSeries.coefficientFrobenius p f x := RingEquiv.congr_fun hσ x
    rw [hx, LaurentSeries.coe_coefficientFrobenius, LaurentSeries.valuation_mapRingHom]
  have hvX : Valued.v (HahnSeries.single 1 (1 : k) : k⸨X⸩) = WithZero.exp (-1) := by
    rw [LaurentSeries.valuation_eq_exp_neg_order hX_ne, HahnSeries.order_single one_ne_zero]
  refine ⟨C.blocks, C.exponent, C.rank, C.coprime, fun i => ?_,
    ⟨D.isoPiStandardBlock (HahnSeries.single 1 1) hX_ne C⟩⟩
  exact simple_standardBlock σ (HahnSeries.single 1 1) hX_ne (C.rank i).pos (C.coprime i) hσX hv
    (Or.inl hvX)

end EqualCharacteristic

end TauCeti.FiniteIsocrystal
