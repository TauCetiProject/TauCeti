/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Lattice.AdaptedMutation

import Mathlib.Tactic.Ring

/-!
# Weight-gcd normalization of skew lattice data and adapted bases

Given a `TauCeti.SkewLatticeDatum` `d` on `N` and a natural number `g`, the sublattice
`N°_g = {n ∈ N | g • n ∈ N°}` together with the unchanged unfrozen sublattice `N_uf` and the
rescaled skew form `g {-, -}` again forms a `SkewLatticeDatum`
(`SkewLatticeDatum.divDualSublattice`).

When `g > 0` and multiplication by `g` maps `N°_g` surjectively onto `N°` — in particular whenever
`g` divides every weight `d_i` of an adapted basis `B` — multiplication by `g` gives a `ℤ`-linear
isomorphism `N°_g ≃ₗ[ℤ] N°` (`SkewLatticeDatum.divDualSublatticeEquiv`), and its dual gives
`M° ≃ₗ[ℤ] M°_g` (`SkewLatticeDatum.divDualLatticeEquiv`). On an adapted basis `B` whose weights
are all divisible by `g > 0`, dividing the weights by `g` yields an adapted basis
`AdaptedBasis.divDualSublattice` of `d.divDualSublattice g` whose dual basis corresponds to `B`'s
dual basis under `divDualLatticeEquiv`, and which preserves exchange entries `ε_{ij}` and commutes
with signed mutation.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1.
* V. Fock and A. Goncharov, *Cluster ensembles, quantization and the dilogarithm*,
  Ann. Sci. Éc. Norm. Supér. 42 (2009), §1.2.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

section FixedData

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  (d : SkewLatticeDatum N)

/-- The normalized skew lattice datum with `N°_g = {n ∈ N | g • n ∈ N°}`, unchanged `N_uf`,
and rescaled skew form `g {-, -}`. -/
def divDualSublattice (g : ℕ) : SkewLatticeDatum N where
  unfrozen := d.unfrozen
  unfrozen_saturated := d.unfrozen_saturated
  dualSublattice := d.dualSublattice.comap (DistribSMul.toLinearMap ℤ N g)
  dualSublattice_finiteIndex := by
    change (d.dualSublattice.toAddSubgroup.comap
      (DistribSMul.toLinearMap ℤ N g).toAddMonoidHom).FiniteIndex
    infer_instance
  form := (g : ℚ) • d.form
  form_skew x y := by simp [d.form_skew x y]
  form_unfrozen_dualSublattice_den_eq_one {x y} hx hy := by
    have hmem : g • y ∈ d.dualSublattice := by simpa using hy
    have hform : ((g : ℚ) • d.form) x y = d.form x (g • y) := by
      simp [map_nsmul, nsmul_eq_mul]
    rw [hform]
    exact d.form_unfrozen_dualSublattice_den_eq_one hx hmem
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy := by
    have hy_uf : g • y ∈ d.unfrozen := d.unfrozen.nsmul_mem hy.1 g
    have hy_dual : g • y ∈ d.dualSublattice := by simpa using hy.2
    have hform : ((g : ℚ) • d.form) x y = d.form x (g • y) := by
      simp [map_nsmul, nsmul_eq_mul]
    rw [hform]
    exact d.form_unfrozen_inf_dualSublattice_den_eq_one x ⟨hy_uf, hy_dual⟩

@[simp]
theorem divDualSublattice_unfrozen (g : ℕ) :
    (d.divDualSublattice g).unfrozen = d.unfrozen :=
  (rfl)

@[simp]
theorem mem_divDualSublattice_dualSublattice_iff (g : ℕ) (n : N) :
    n ∈ (d.divDualSublattice g).dualSublattice ↔ g • n ∈ d.dualSublattice :=
  Iff.rfl

@[simp]
theorem divDualSublattice_form (g : ℕ) (x y : N) :
    (d.divDualSublattice g).form x y = (g : ℚ) * d.form x y :=
  (rfl)

/-- Multiplication by `g > 0` gives an isomorphism `N°_g ≃ₗ[ℤ] N°` whenever every element of
`N°` is divisible by `g` in `N`. -/
def divDualSublatticeEquiv (g : ℕ) (hg : 0 < g)
    (hdiv : ∀ x ∈ d.dualSublattice, ∃ n : N, g • n = x) :
    (d.divDualSublattice g).dualSublattice ≃ₗ[ℤ] d.dualSublattice :=
  LinearEquiv.ofBijective
    { toFun x := ⟨g • x.val, (d.mem_divDualSublattice_dualSublattice_iff g x.val).mp x.property⟩
      map_add' x y := by ext1; exact smul_add g x.val y.val
      map_smul' c x := by ext1; exact smul_comm g c x.val }
    ⟨fun x y hxy ↦ by
        ext1
        have h' : (g : ℤ) • x.val = (g : ℤ) • y.val := by
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_smul_eq_nsmul] using
            congrArg Subtype.val hxy
        exact smul_right_injective N (Int.natCast_ne_zero.mpr hg.ne') h',
      fun y ↦ by
        obtain ⟨n, hn⟩ := hdiv y.val y.property
        refine ⟨⟨n, (d.mem_divDualSublattice_dualSublattice_iff g n).mpr ?_⟩, ?_⟩
        · simpa only [hn] using y.property
        · ext1; exact hn⟩

@[simp]
theorem divDualSublatticeEquiv_apply (g : ℕ) (hg : 0 < g)
    (hdiv : ∀ x ∈ d.dualSublattice, ∃ n : N, g • n = x)
    (x : (d.divDualSublattice g).dualSublattice) :
    ((d.divDualSublatticeEquiv g hg hdiv x : d.dualSublattice) : N) = g • (x : N) :=
  (rfl)

/-- Contravariant dual-lattice isomorphism `M° ≃ₗ[ℤ] M°_g` induced by multiplication by `g` on
`N°_g ≃ₗ[ℤ] N°`. -/
def divDualLatticeEquiv (g : ℕ) (hg : 0 < g)
    (hdiv : ∀ x ∈ d.dualSublattice, ∃ n : N, g • n = x) :
    Module.Dual ℤ d.dualSublattice ≃ₗ[ℤ]
      Module.Dual ℤ (d.divDualSublattice g).dualSublattice :=
  (d.divDualSublatticeEquiv g hg hdiv).dualMap

@[simp]
theorem divDualLatticeEquiv_apply (g : ℕ) (hg : 0 < g)
    (hdiv : ∀ x ∈ d.dualSublattice, ∃ n : N, g • n = x)
    (φ : Module.Dual ℤ d.dualSublattice)
    (y : (d.divDualSublattice g).dualSublattice) :
    d.divDualLatticeEquiv g hg hdiv φ y = φ (d.divDualSublatticeEquiv g hg hdiv y) :=
  (rfl)

end FixedData

namespace AdaptedBasis

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*}

/-- If `g` divides every weight of an adapted basis `B`, then every element of `N°` is `g` times
an element of `N`. -/
theorem exists_nsmul_eq_of_dvd_weight (B : d.AdaptedBasis I) {g : ℕ}
    (hdvd : ∀ i, g ∣ B.weight i) :
    ∀ x ∈ d.dualSublattice, ∃ n : N, g • n = x := by
  have := B.finite_index
  classical
  let := Fintype.ofFinite I
  intro x hx
  refine ⟨∑ i, (B.dualSublatticeBasis.repr ⟨x, hx⟩ i * (B.weight i / g : ℕ)) • B.basis i, ?_⟩
  rw [Finset.smul_sum]
  calc
    ∑ i, g • (B.dualSublatticeBasis.repr ⟨x, hx⟩ i * (B.weight i / g : ℕ)) • B.basis i
      = ∑ i, B.dualSublatticeBasis.repr ⟨x, hx⟩ i • (B.weight i • B.basis i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_comm g, ← Nat.cast_smul_eq_nsmul ℤ g, smul_smul, mul_assoc,
          mul_comm ((B.weight i / g : ℕ) : ℤ), ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i),
          ← smul_smul, Nat.cast_smul_eq_nsmul ℤ]
    _ = x := by
        simpa only [← B.dualSublatticeBasis_apply, Submodule.coe_sum,
          SetLike.val_smul] using congrArg Subtype.val (B.dualSublatticeBasis.sum_repr ⟨x, hx⟩)

/-- Normalize an adapted basis by dividing every weight by a common divisor `g > 0`. -/
def divDualSublattice (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) : (d.divDualSublattice g).AdaptedBasis I where
  basis := B.basis
  unfrozenIndex := B.unfrozenIndex
  span_unfrozen := B.span_unfrozen
  weight i := B.weight i / g
  weight_pos i := Nat.div_pos (Nat.le_of_dvd (B.weight_pos i) (hdvd i)) hg
  span_dualSublattice := by
    have := B.finite_index
    classical
    let := Fintype.ofFinite I
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, mem_divDualSublattice_dualSublattice_iff, smul_smul,
        Nat.mul_div_cancel' (hdvd i)]
      exact B.weight_smul_basis_mem i
    · rw [mem_divDualSublattice_dualSublattice_iff, B.mem_dualSublattice_iff] at hx
      have hdvd' : ∀ i, ((B.weight i / g : ℕ) : ℤ) ∣ B.basis.repr x i := fun i ↦ by
        have hxi := hx i
        rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, ← Nat.mul_div_cancel' (hdvd i),
          Nat.cast_mul] at hxi
        exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hg.ne') hxi
      choose q hq using hdvd'
      rw [← B.basis.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [hq i, mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul ℤ]
      exact Submodule.smul_mem _ (q i) (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
theorem divDualSublattice_basis (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) :
    (B.divDualSublattice g hg hdvd).basis = B.basis :=
  (rfl)

@[simp]
theorem divDualSublattice_unfrozenIndex (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) :
    (B.divDualSublattice g hg hdvd).unfrozenIndex = B.unfrozenIndex :=
  (rfl)

@[simp]
theorem divDualSublattice_weight (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i : I) :
    (B.divDualSublattice g hg hdvd).weight i = B.weight i / g :=
  (rfl)

theorem divDualSublattice_dualSublatticeBasis_apply (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i : I) :
    ((B.divDualSublattice g hg hdvd).dualSublatticeBasis i : N) = (B.weight i / g) • B.basis i := by
  simp

/-- Multiplication by `g` carries the normalized dual-sublattice basis onto the original one. -/
@[simp]
theorem divDualSublatticeEquiv_dualSublatticeBasis (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i : I) :
    d.divDualSublatticeEquiv g hg (B.exists_nsmul_eq_of_dvd_weight hdvd)
        ((B.divDualSublattice g hg hdvd).dualSublatticeBasis i) =
      B.dualSublatticeBasis i := by
  ext1
  rw [divDualSublatticeEquiv_apply, divDualSublattice_dualSublatticeBasis_apply,
    B.dualSublatticeBasis_apply, smul_smul, Nat.mul_div_cancel' (hdvd i)]

/-- The induced dual-lattice isomorphism carries the dual basis of `N°` onto the dual basis of
`N°_g`. -/
theorem divDualLatticeEquiv_dualBasis [DecidableEq I] (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i : I) :
    letI : Finite I := B.finite_index
    d.divDualLatticeEquiv g hg (B.exists_nsmul_eq_of_dvd_weight hdvd)
        (B.dualSublatticeBasis.dualBasis i) =
      (B.divDualSublattice g hg hdvd).dualSublatticeBasis.dualBasis i := by
  have := B.finite_index
  refine (B.divDualSublattice g hg hdvd).dualSublatticeBasis.ext fun j ↦ ?_
  rw [divDualLatticeEquiv_apply, B.divDualSublatticeEquiv_dualSublatticeBasis,
    B.dualSublatticeBasis.dualBasis_apply_self,
    (B.divDualSublattice g hg hdvd).dualSublatticeBasis.dualBasis_apply_self]

/-- Weight-gcd normalization preserves every rational exchange entry `ε_{ij}`. -/
@[simp]
theorem exchangeEntry_divDualSublattice (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i j : I) :
    (B.divDualSublattice g hg hdvd).exchangeEntry i j = B.exchangeEntry i j := by
  rw [exchangeEntry_def, exchangeEntry_def, divDualSublattice_basis, divDualSublattice_weight,
    divDualSublattice_form]
  have hmul : (g : ℚ) * ((B.weight j / g : ℕ) : ℚ) = (B.weight j : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (hdvd j)
  calc
    (g : ℚ) * d.form (B.basis i) (B.basis j) * ((B.weight j / g : ℕ) : ℚ)
      = d.form (B.basis i) (B.basis j) * ((g : ℚ) * ((B.weight j / g : ℕ) : ℚ)) := by ring
    _ = d.form (B.basis i) (B.basis j) * (B.weight j : ℚ) := by rw [hmul]

/-- Weight-gcd normalization preserves every integer exchange entry `ε_{ij}` when at least one
index is unfrozen. -/
@[simp]
theorem exchangeEntryInt_divDualSublattice (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (i j : I)
    (h : i ∈ (B.divDualSublattice g hg hdvd).unfrozenIndex ∨
      j ∈ (B.divDualSublattice g hg hdvd).unfrozenIndex) :
    (B.divDualSublattice g hg hdvd).exchangeEntryInt i j h =
      B.exchangeEntryInt i j (by simpa only [divDualSublattice_unfrozenIndex] using h) := by
  apply Int.cast_injective (α := ℚ)
  simp

/-- Weight-gcd normalization commutes with signed mutation. -/
theorem mutate_divDualSublattice [DecidableEq I] (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : k ∈ (B.divDualSublattice g hg hdvd).unfrozenIndex)
    (hdvd' : ∀ i, g ∣ (B.mutate k hk ε).weight i) :
    (B.divDualSublattice g hg hdvd).mutate k hk' ε =
      (B.mutate k hk ε).divDualSublattice g hg hdvd' := by
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · rw [(B.divDualSublattice g hg hdvd).mutate_basis_of_ne k hk' ε hi,
      divDualSublattice_basis, divDualSublattice_basis, B.mutate_basis_of_ne k hk ε hi,
      exchangeEntryInt_divDualSublattice]

end AdaptedBasis

end TauCeti.SkewLatticeDatum
