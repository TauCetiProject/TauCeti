/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.StandardLattice
public import TauCeti.Algebra.Module.Lattice.TraceFiltration
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Lattice
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# The filtration induced by a lattice in a scalar extension

Let `A` be a commutative ring and `B` a field that is an `A`-algebra, both algebras over a ring `L`,
and let `t ∈ B` be the image of `ϖ ∈ A`, assumed nonzero. An `A`-submodule `Λ` of `B ⊗[L] D` induces
a decreasing filtration of the `L`-module `D`,

```text
F^i = {d ∈ D | t ^ (-i) ⊗ d ∈ Λ} = {d ∈ D | 1 ⊗ d ∈ t ^ i Λ}.
```

When `A` is a discrete valuation ring with fraction field `B` and `ϖ` is a uniformizer, the
filtration does not depend on `ϖ`, it is exhaustive if `Λ` spans `B ⊗[L] D`, and it is separated if
`Λ` is finitely generated and `L` is a field. If `d ∈ F^i`, then the class of `1 ⊗ d` lies in the
`i`-th step of the trace filtration (`Submodule.traceFiltration`) that `Λ` induces on the reduction
of the standard lattice. If `L` is a field and `Λ` is a full lattice, the elementary divisors of `Λ`
relative to the standard lattice bound the indices at which `F` jumps.

Every decreasing filtration `F` of a vector space `D` over a field `L` is induced by an
`A`-submodule, if `ϖ` is a nonzero nonunit and `A → B` is injective: the submodule
`Fil⁰ (B ⊗ D) = ∑ᵢ t ^ (-i) A ⊗ F^i` induces `F`. It is a full lattice if `D` is finite-dimensional
and `F` is exhaustive and separated. In the other direction, the filtration forgets a large part of
`Λ` in general. The files in `TauCeti.Algebra.Module.Lattice.GaloisStable` show that it determines
`Λ` if `Λ` is stable under a suitable group action.

## Main definitions

* `TauCeti.rationalFiltration`: the filtration of `D` induced by an `A`-submodule of `B ⊗[L] D`.

## Main results

* `TauCeti.rationalFiltration_antitone`: the filtration is decreasing.
* `TauCeti.rationalFiltration_eq_of_irreducible`: it does not depend on the uniformizer.
* `TauCeti.rationalFiltration_zpow_smul`: replacing `Λ` by `t ^ n Λ` shifts the index by `n`.
* `TauCeti.iSup_rationalFiltration`: it is exhaustive if `Λ` spans `B ⊗[L] D`.
* `TauCeti.iInf_rationalFiltration`: it is separated if `Λ` is finitely generated and `L`
  is a field.
* `TauCeti.rationalFiltration_filtrationLattice`: a decreasing filtration `F` is the one induced by
  the submodule `Fil⁰ (B ⊗ D)` (`TauCeti.filtrationLattice`).
* `TauCeti.mk_toStandardLattice_mem_traceFiltration`: its `i`-th step maps to the `i`-th step of the
  trace filtration.
* `TauCeti.rationalFiltration_eq_top_of_forall_le`,
  `TauCeti.rationalFiltration_eq_bot_of_forall_lt`: its `i`-th step is everything if all
  elementary divisors of `Λ` are at most `-i`, and zero if they are all greater than `-i`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
-/

public section

open IsLocalRing TensorProduct
open scoped Pointwise

namespace TauCeti

section Definition

variable {L A B D : Type*} [CommRing L] [CommRing A] [Field B] [Algebra L A] [Algebra L B]
  [Algebra A B] [IsScalarTower L A B] [AddCommGroup D] [Module L D]

/-- The filtration of `D` induced by an `A`-submodule `Λ` of `B ⊗[L] D`: its `i`-th step consists
of the `d` with `t⁻ⁱ ⊗ d ∈ Λ`, where `t` is the image of `ϖ` in `B`. It is formed by the vectors of
`tⁱ Λ` that are rational over `L`, in contrast to filtrations of the reduction of a lattice modulo
`t` such as `Submodule.traceFiltration`. -/
def rationalFiltration (ϖ : A) (Λ : Submodule A (B ⊗[L] D)) (i : ℤ) : Submodule L D :=
  (Λ.restrictScalars L).comap (TensorProduct.mk L B D (algebraMap A B ϖ ^ (-i)))

variable {ϖ : A} {Λ Λ' : Submodule A (B ⊗[L] D)}

/-- A vector `d` lies in the `i`-th step of the filtration induced by `Λ` exactly when
`t⁻ⁱ ⊗ d ∈ Λ`. -/
@[simp]
theorem mem_rationalFiltration {i : ℤ} {d : D} :
    d ∈ rationalFiltration ϖ Λ i ↔ (algebraMap A B ϖ ^ (-i)) ⊗ₜ[L] d ∈ Λ :=
  Iff.rfl

/-- A larger submodule induces a larger filtration. -/
@[gcongr]
theorem rationalFiltration_mono (h : Λ ≤ Λ') : rationalFiltration ϖ Λ ≤ rationalFiltration ϖ Λ' :=
  fun _ _ hd ↦ mem_rationalFiltration.mpr (h (mem_rationalFiltration.mp hd))

/-- A vector `d` lies in the `i`-th step of the filtration induced by `Λ` exactly when
`1 ⊗ d ∈ tⁱ Λ`. -/
theorem mem_rationalFiltration_iff_one_tmul_mem {π : Bˣ} (hπ : (π : B) = algebraMap A B ϖ) {i : ℤ}
    {d : D} : d ∈ rationalFiltration ϖ Λ i ↔ (1 : B) ⊗ₜ[L] d ∈ π ^ i • Λ := by
  -- The units of `B` act on `B ⊗[L] D` both through the left factor and through the `B`-module
  -- structure. The two agree only after unfolding, so the general lemma is not used by `rw`.
  refine Iff.trans ?_ Submodule.mem_zpow_smul_iff_zpow_neg_smul_mem.symm
  rw [mem_rationalFiltration, hπ, smul_tmul', smul_eq_mul, mul_one]

/-- Replacing `Λ` by `tⁿ Λ` shifts the filtration by `n`. -/
theorem rationalFiltration_zpow_smul {π : Bˣ} (hπ : (π : B) = algebraMap A B ϖ) (n i : ℤ) :
    rationalFiltration ϖ (π ^ n • Λ) i = rationalFiltration ϖ Λ (i + n) := by
  ext d
  rw [mem_rationalFiltration_iff_one_tmul_mem hπ, mem_rationalFiltration_iff_one_tmul_mem hπ,
    smul_smul, ← zpow_add]

/-- If the image of `ϖ` in `B` is nonzero, the filtration induced by a submodule is decreasing. -/
theorem rationalFiltration_antitone (hϖ : algebraMap A B ϖ ≠ 0) :
    Antitone (rationalFiltration ϖ Λ) := by
  intro i j hij d hd
  have hπ : (Units.mk0 _ hϖ : B) = algebraMap A B ϖ := Units.val_mk0 hϖ
  rw [mem_rationalFiltration_iff_one_tmul_mem hπ] at hd ⊢
  exact Submodule.zpow_smul_le_zpow_smul hπ hij Λ hd

/-- The filtration induced by a submodule that spans `B ⊗[L] D` over `B` is exhaustive, if `B` is
the localization of `A` away from `ϖ`. For a uniformizer `ϖ` of a discrete valuation ring `A` with
fraction field `B`, this holds by `Irreducible.isLocalizationAway_fractionRing`. -/
theorem iSup_rationalFiltration [IsLocalization.Away ϖ B]
    (hΛ : Submodule.span B (Λ : Set (B ⊗[L] D)) = ⊤) : ⨆ i, rationalFiltration ϖ Λ i = ⊤ := by
  refine eq_top_iff.mpr fun d _ ↦ ?_
  -- Some multiple `ϖⁿ • (1 ⊗ d)` lies in `Λ`, so `d` lies in the step of index `-n`.
  obtain ⟨⟨r, hr⟩, hd⟩ := multiple_mem_span_of_mem_localization_span (Submonoid.powers ϖ) B
    (Λ : Set (B ⊗[L] D)) (1 ⊗ₜ[L] d) (hΛ ▸ Submodule.mem_top)
  rw [Submodule.span_eq, Submonoid.mk_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one] at hd
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hr
  refine Submodule.mem_iSup_of_mem (-n : ℤ) (mem_rationalFiltration.mpr ?_)
  rwa [neg_neg, zpow_natCast, ← map_pow]

/-- Let `A` be a Noetherian local ring, `ϖ` an element of its maximal ideal with nonzero image in
`B`, and `B` faithfully flat over `L`, for example `L` a field. Then the filtration of `D` induced
by a finitely generated `A`-submodule of `B ⊗[L] D` is separated. -/
theorem iInf_rationalFiltration [IsLocalRing A] [IsNoetherianRing A] [Module.FaithfullyFlat L B]
    (hϖ : ϖ ∈ maximalIdeal A) (h0 : algebraMap A B ϖ ≠ 0) (hΛ : Λ.FG) :
    ⨅ i, rationalFiltration ϖ Λ i = ⊥ := by
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  have hd (i : ℤ) := mem_rationalFiltration.mp ((Submodule.mem_iInf _).mp hd i)
  have := Module.Finite.iff_fg.mpr hΛ
  -- The vector `1 ⊗ d = ϖⁿ • (ϖ⁻ⁿ ⊗ d)` lies in `𝔪ⁿ Λ` for all `n`, so it is zero.
  have h : (⟨1 ⊗ₜ[L] d, by simpa using hd 0⟩ : Λ) = 0 := by
    rw [← Submodule.mem_bot A, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Λ) _
      (maximalIdeal.isMaximal A).ne_top]
    refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
    convert Submodule.smul_mem_smul (Ideal.pow_mem_pow hϖ n)
      (Submodule.mem_top (x := (⟨_, hd n⟩ : Λ))) using 1
    ext
    simp [smul_tmul', Algebra.smul_def, h0]
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := L) (B := B) D
    (by simpa using congrArg Subtype.val h)

end Definition

/-- If `ϖ` is a nonzero nonunit of `A ⊆ B`, then the filtration induced by the submodule
`Fil⁰ (B ⊗ D)` of a decreasing filtration `F` of `D` is `F` itself. -/
theorem rationalFiltration_filtrationLattice {L A B D : Type*} [Field L] [CommRing A] [Field B]
    [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [FaithfulSMul A B]
    [AddCommGroup D] [Module L D] {ϖ : A} (hϖ : ϖ ≠ 0) (hϖu : ¬IsUnit ϖ) {F : ℤ → Submodule L D}
    (hF : Antitone F) : rationalFiltration ϖ (filtrationLattice B ϖ F) = F := by
  ext i d
  rw [mem_rationalFiltration, zpow_neg_tmul_mem_filtrationLattice_iff hϖ hϖu hF]

section DiscreteValuationRing

variable {L A B D : Type*} [CommRing L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A} {Λ : Submodule A (B ⊗[L] D)}

/-- Over a discrete valuation ring, the filtration does not depend on the uniformizer. -/
theorem rationalFiltration_eq_of_irreducible {ϖ' : A} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    rationalFiltration ϖ Λ = rationalFiltration ϖ' Λ := by
  have hπ := IsLocalization.map_units B ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩
  have hπ' := IsLocalization.map_units B ⟨ϖ', mem_nonZeroDivisors_of_ne_zero hϖ'.ne_zero⟩
  ext i d
  rw [mem_rationalFiltration_iff_one_tmul_mem (π := hπ.unit) hπ.unit_spec,
    mem_rationalFiltration_iff_one_tmul_mem (π := hπ'.unit) hπ'.unit_spec,
    Submodule.zpow_smul_eq_zpow_smul_of_irreducible hϖ hϖ' hπ.unit_spec hπ'.unit_spec]

/-- If `d` lies in the `i`-th step of the filtration induced by `Λ`, then the class of `1 ⊗ d` lies
in the `i`-th step of the trace filtration of `Λ`. -/
theorem mk_toStandardLattice_mem_traceFiltration (hϖ : Irreducible ϖ) {i : ℤ} {d : D}
    (hd : d ∈ rationalFiltration ϖ Λ i) :
    Submodule.Quotient.mk (toStandardLattice L A B d) ∈
      (standardLattice L A B D).traceFiltration B Λ i := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  exact (Submodule.mem_traceFiltration_iff hϖ hπ).mpr
    ⟨_, by rwa [coe_toStandardLattice, ← mem_rationalFiltration_iff_one_tmul_mem hπ], rfl⟩

/-- The filtration induced by a full lattice is everything at the indices `i` for which every
elementary divisor is at most `-i`. -/
theorem rationalFiltration_eq_top_of_forall_le [Module.Finite L D] [Λ.IsFullLattice B]
    (hϖ : Irreducible ϖ) {i : ℤ}
    (h : ∀ a ∈ (standardLattice L A B D).latticeElementaryDivisors B Λ, a ≤ -i) :
    rationalFiltration ϖ Λ i = ⊤ := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  exact eq_top_iff.mpr fun d _ ↦ (mem_rationalFiltration_iff_one_tmul_mem hπ).mpr
    (Submodule.le_zpow_smul_of_forall_le hϖ hπ h (one_tmul_mem_standardLattice L A B d))

end DiscreteValuationRing

section Field

variable {L A B D : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A} {Λ : Submodule A (B ⊗[L] D)}

/-- The filtration induced by a full lattice vanishes at the indices `i` for which every
elementary divisor is greater than `-i`. -/
theorem rationalFiltration_eq_bot_of_forall_lt [FiniteDimensional L D] [Λ.IsFullLattice B]
    (hϖ : Irreducible ϖ) {i : ℤ}
    (h : ∀ a ∈ (standardLattice L A B D).latticeElementaryDivisors B Λ, -i < a) :
    rationalFiltration ϖ Λ i = ⊥ := by
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  have hd := mk_toStandardLattice_mem_traceFiltration hϖ hd
  rwa [Submodule.traceFiltration_eq_bot_of_forall_lt h, Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero, toStandardLattice_mem_smul_top_iff] at hd

end Field

end TauCeti
