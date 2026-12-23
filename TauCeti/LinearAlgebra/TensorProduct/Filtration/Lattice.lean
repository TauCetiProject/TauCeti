/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Basis.Filtration

/-!
# The lattice `Fil⁰ (B ⊗ D)` of a filtered vector space

Let `K` be a field, `A` a `K`-algebra with an element `ϖ`, and `B` a field containing `A` in
which `t = ϖ` is invertible; the motivating case is a discrete valuation ring `A = B_dR⁺` with
uniformizer `t` and fraction field `B = B_dR`, filtered by `Fil^j B = t^j A`. For a decreasing
filtration `F` of a `K`-vector space `D`, the degree-zero step of the convolution filtration on
`B ⊗[K] D` is

`Fil⁰ (B ⊗ D) = ∑ᵢ t⁻ⁱ A ⊗ F i`,

the `A`-span of the vectors `t⁻ⁱ ⊗ x` with `x ∈ F i` (`TauCeti.filtrationLattice`). For a
filtered module `D` over a `p`-adic field `K` and `A = B_dR⁺` this is the de Rham lattice
`Fil⁰ (B_dR ⊗ D)`, which over the completed algebraic closure `C` replaces the Hodge filtration in
Colmez and Nizioł's filtered `(φ, N)`-modules.

When `ϖ ≠ 0` and `A → B` is injective, and the filtration is exhaustive and separated on a
finite-dimensional `D`, `Fil⁰ (B ⊗ D)` is a free full `A`-lattice in `B ⊗[K] D`: if `bₖ` is a basis
adapted to `F` with jumps `hₖ`, it has the `A`-basis `t^(-hₖ) ⊗ bₖ`. When moreover `ϖ` is not a
unit of `A`, the lattice determines the filtration: `t⁻ⁱ ⊗ x` lies in it exactly when `x ∈ F i`.
Consequently a linear map `D → D'` is filtered exactly when its scalar extension carries one
lattice into the other, and the filtration is recovered from its lattice. The construction is
compatible with duality: the lattice of the dual filtration `Fil^j D^∨ = (Fil^(1 - j) D)^⊥` is the
`A`-dual of `Fil⁰ (B ⊗ D)` under the scalar-extended evaluation pairing. A linear form `μ` on `D`
sends `Fil⁰ (B ⊗ D)` into `t^j A` exactly when it kills `F (1 - j)`.

## Main definitions

* `TauCeti.filtrationLattice B ϖ F`: the `A`-span of the vectors `t⁻ⁱ ⊗ x`, `x ∈ F i`, in
  `B ⊗[K] D`, where `t` is the image of `ϖ` in `B`.

## Main results

* `TauCeti.mem_filtrationLattice_iff_of_basis`: in a basis adapted to `F` with jumps `h`, a vector
  lies in the lattice exactly when its `k`-th coordinate times `t^(h k)` lies in `A`.
* `TauCeti.isFullLattice_filtrationLattice`, `TauCeti.free_filtrationLattice`: the lattice of an
  exhaustive and separated filtration of a finite-dimensional space is a free full lattice.
* `TauCeti.filtrationLattice_le_comap_span_zpow_iff`: a linear form sends the lattice into
  `t^j A` exactly when it kills `F (1 - j)`.
* `TauCeti.zpow_neg_tmul_mem_filtrationLattice_iff`: `t⁻ⁱ ⊗ x` lies in the lattice exactly when
  `x ∈ F i`.
* `TauCeti.filtrationLattice_le_comap_iff`: a linear map is filtered exactly when its scalar
  extension carries lattice into lattice; `TauCeti.filtrationLattice_le_filtrationLattice_iff`
  and `TauCeti.filtrationLattice_inj` are the case of the identity.
* `TauCeti.mem_filtrationLattice_dualAnnihilator_iff`: the lattice of the dual filtration is the
  integral dual of the lattice.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.3.1 and the proof of Theorem 5.8.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §10.1.
-/

public section

open Module TensorProduct Submodule
open TauCeti.Module.Dual (baseChangeEvaluation)

namespace TauCeti

variable {K A B D D' : Type*} [Field K] [CommRing A] [Field B] [Algebra A B] [Algebra K B]
  [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

variable (B) in
/-- The degree-zero step `Fil⁰ (B ⊗ D) = ∑ᵢ t⁻ⁱ A ⊗ F i` of the convolution filtration on
`B ⊗[K] D`, for `t` the image of `ϖ` in `B` and a filtration `F` of `D`: the `A`-span of the
vectors `t⁻ⁱ ⊗ x` with `x ∈ F i`. For `A = B_dR⁺` with uniformizer `t` and `B = B_dR` this is the
de Rham lattice `Fil⁰ (B_dR ⊗ D)` of a filtered vector space `D`. -/
def filtrationLattice (ϖ : A) (F : ℤ → Submodule K D) : Submodule A (B ⊗[K] D) :=
  span A (⋃ i, (fun x ↦ (algebraMap A B ϖ ^ (-i)) ⊗ₜ[K] x) '' F i)

variable {ϖ : A} {F : ℤ → Submodule K D} {G : ℤ → Submodule K D'}

/-- The generators: `t⁻ⁱ ⊗ x` lies in `Fil⁰ (B ⊗ D)` for `x ∈ F i`. -/
theorem zpow_neg_tmul_mem_filtrationLattice {i : ℤ} {x : D} (hx : x ∈ F i) :
    (algebraMap A B ϖ ^ (-i)) ⊗ₜ[K] x ∈ filtrationLattice B ϖ F :=
  subset_span (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩)

/-- A submodule contains `Fil⁰ (B ⊗ D)` exactly when it contains the generators `t⁻ⁱ ⊗ x`,
`x ∈ F i`. -/
theorem filtrationLattice_le_iff {P : Submodule A (B ⊗[K] D)} :
    filtrationLattice B ϖ F ≤ P ↔ ∀ i, ∀ x ∈ F i, (algebraMap A B ϖ ^ (-i)) ⊗ₜ[K] x ∈ P := by
  simp only [filtrationLattice, span_le, Set.iUnion_subset_iff, Set.image_subset_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- `Fil⁰ (B ⊗ D)` is monotone in the filtration. -/
theorem filtrationLattice_mono {F' : ℤ → Submodule K D} (h : F ≤ F') :
    filtrationLattice B ϖ F ≤ filtrationLattice B ϖ F' :=
  filtrationLattice_le_iff.mpr fun _ _ hx ↦ zpow_neg_tmul_mem_filtrationLattice (h _ hx)

/-- The scalar extension of a filtered linear map carries `Fil⁰ (B ⊗ D)` into
`Fil⁰ (B ⊗ D')`. -/
theorem baseChange_mem_filtrationLattice (f : D →ₗ[K] D') (hf : ∀ i, F i ≤ (G i).comap f)
    {y : B ⊗[K] D} (hy : y ∈ filtrationLattice B ϖ F) :
    f.baseChange B y ∈ filtrationLattice B ϖ G := by
  have : filtrationLattice B ϖ F ≤
      (filtrationLattice B ϖ G).comap ((f.baseChange B).restrictScalars A) :=
    filtrationLattice_le_iff.mpr fun i x hx ↦
      zpow_neg_tmul_mem_filtrationLattice (F := G) (hf i hx)
  exact this hy

/-! ### Integrality of powers of `t` -/

variable [Algebra K A] [IsScalarTower K A B]

/-- A nonnegative power of `t` times a scalar of `K` lies in `A`. -/
private theorem zpow_mul_algebraMap_mem_one {n : ℤ} (hn : 0 ≤ n) (c : K) :
    algebraMap A B ϖ ^ n * algebraMap K B c ∈ (1 : Submodule A B) := by
  lift n to ℕ using hn
  exact mem_one.mpr ⟨ϖ ^ n * algebraMap K A c, by simp [IsScalarTower.algebraMap_apply K A B]⟩

/-- If `ϖ` is a nonzero nonunit of `A ⊆ B`, a negative power of `t` times a nonzero scalar of `K`
does not lie in `A`. -/
private theorem eq_zero_of_zpow_mul_algebraMap_mem_one [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) {n : ℤ} (hn : n < 0) {c : K}
    (h : algebraMap A B ϖ ^ n * algebraMap K B c ∈ (1 : Submodule A B)) : c = 0 := by
  by_contra hc
  have ht : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ
  have hc' : algebraMap K B c ≠ 0 := (map_ne_zero_iff _ (algebraMap K B).injective).mpr hc
  obtain ⟨a, ha⟩ := mem_one.mp h
  obtain ⟨a', ha'⟩ := mem_one.mp <| zpow_mul_algebraMap_mem_one (A := A) (B := B) (ϖ := ϖ)
    (show 0 ≤ -1 - n by omega) c⁻¹
  -- `t⁻¹ = (tⁿ c) (t^(-1-n) c⁻¹)` would lie in `A`, making `ϖ` a unit.
  refine hϖu (IsUnit.of_mul_eq_one (a * a') (FaithfulSMul.algebraMap_injective A B ?_))
  have e : algebraMap A B ϖ * algebraMap A B ϖ ^ n * algebraMap A B ϖ ^ (-1 - n) = 1 := by
    rw [← zpow_one_add₀ ht, ← zpow_add₀ ht, show 1 + n + (-1 - n) = 0 by ring, zpow_zero]
  rw [map_mul, map_mul, ha, ha', map_one, map_inv₀]
  calc _ = (algebraMap A B ϖ * algebraMap A B ϖ ^ n * algebraMap A B ϖ ^ (-1 - n)) *
        (algebraMap K B c * (algebraMap K B c)⁻¹) := by ring
    _ = 1 := by rw [e, mul_inv_cancel₀ hc', one_mul]

/-- If `ϖ` is a nonzero nonunit of `A ⊆ B` and `c t^(j - 1) ∈ t^j A` for a scalar `c` of `K`,
then `c = 0`. -/
private theorem eq_zero_of_smul_zpow_sub_one_mem_span [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) {j : ℤ} {c : K}
    (h : c • algebraMap A B ϖ ^ (j - 1) ∈ span A {algebraMap A B ϖ ^ j}) : c = 0 := by
  have ht : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ
  obtain ⟨a, ha⟩ := mem_span_singleton.mp h
  refine eq_zero_of_zpow_mul_algebraMap_mem_one (B := B) hϖ hϖu (show (-1 : ℤ) < 0 by omega)
    (mem_one.mpr ⟨a, ?_⟩)
  rw [Algebra.smul_def, Algebra.smul_def] at ha
  rw [← mul_left_inj' (zpow_ne_zero j ht), ha, mul_assoc, mul_left_comm, ← zpow_add₀ ht,
    show (-1 : ℤ) + j = j - 1 by ring]

/-! ### Linear forms and the recovery of the filtration -/

/-- **Linear forms on the lattice.** For a decreasing filtration, a linear form `μ` on `D` sends
`Fil⁰ (B ⊗ D)` into `t^j A`, after scalar extension, exactly when it kills `F (1 - j)`. -/
theorem filtrationLattice_le_comap_span_zpow_iff [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) (hF : Antitone F) (μ : Module.Dual K D) (j : ℤ) :
    filtrationLattice B ϖ F ≤
        (span A {algebraMap A B ϖ ^ j}).comap ((μ.baseChange B).restrictScalars A) ↔
      F (1 - j) ≤ LinearMap.ker μ := by
  have ht : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ
  refine ⟨fun h x hx ↦ ?_, fun h ↦ filtrationLattice_le_iff.mpr fun i x hx ↦ ?_⟩
  · have hmem := h (zpow_neg_tmul_mem_filtrationLattice hx)
    rw [mem_comap, LinearMap.restrictScalars_apply, Module.Dual.baseChange_apply_tmul,
      neg_sub] at hmem
    exact eq_zero_of_smul_zpow_sub_one_mem_span hϖ hϖu hmem
  · rw [mem_comap, LinearMap.restrictScalars_apply, Module.Dual.baseChange_apply_tmul,
      mem_span_singleton]
    by_cases hij : 1 - j ≤ i
    · exact ⟨0, by simp [LinearMap.mem_ker.mp (h (hF hij hx))]⟩
    · -- Here `t⁻ⁱ = t^(-i-j) tʲ` with `-i - j ≥ 0`.
      obtain ⟨a, ha⟩ := mem_one.mp <| zpow_mul_algebraMap_mem_one (A := A) (B := B) (ϖ := ϖ)
        (show 0 ≤ -i - j by omega) (μ x)
      refine ⟨a, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, ha, mul_comm (algebraMap K B _), mul_assoc,
        mul_comm (algebraMap K B _), ← mul_assoc, ← zpow_add₀ ht, sub_add_cancel]

/-- **The lattice determines the filtration.** If `ϖ` is a nonzero nonunit of `A ⊆ B`, then for a
decreasing filtration `t⁻ⁱ ⊗ x` lies in `Fil⁰ (B ⊗ D)` exactly when `x ∈ F i`. -/
theorem zpow_neg_tmul_mem_filtrationLattice_iff [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) (hF : Antitone F) {i : ℤ} {x : D} :
    (algebraMap A B ϖ ^ (-i)) ⊗ₜ[K] x ∈ filtrationLattice B ϖ F ↔ x ∈ F i := by
  refine ⟨fun h ↦ ?_, zpow_neg_tmul_mem_filtrationLattice⟩
  by_contra hx
  -- A linear form killing `F i` but not `x` sends the lattice into `t^(1 - i) A`.
  obtain ⟨μ, hμx, hμ⟩ := Submodule.exists_le_ker_of_notMem hx
  have hmem := (filtrationLattice_le_comap_span_zpow_iff hϖ hϖu hF μ (1 - i)).mpr
    (by rwa [sub_sub_cancel]) h
  rw [mem_comap, LinearMap.restrictScalars_apply, Module.Dual.baseChange_apply_tmul,
    show -i = 1 - i - 1 by omega] at hmem
  exact hμx (eq_zero_of_smul_zpow_sub_one_mem_span hϖ hϖu hmem)

/-- **Filtered maps.** A linear map `f : D → D'` sends each `F i` into `G i` exactly when its
scalar extension carries `Fil⁰ (B ⊗ D)` into `Fil⁰ (B ⊗ D')`. -/
theorem filtrationLattice_le_comap_iff [FaithfulSMul A B] (hϖ : ϖ ≠ 0) (hϖu : ¬IsUnit ϖ)
    (hG : Antitone G) (f : D →ₗ[K] D') :
    filtrationLattice B ϖ F ≤
        (filtrationLattice B ϖ G).comap ((f.baseChange B).restrictScalars A) ↔
      ∀ i, F i ≤ (G i).comap f := by
  refine ⟨fun h i x hx ↦ ?_, fun hf _ ↦ baseChange_mem_filtrationLattice f hf⟩
  have hmem := h (zpow_neg_tmul_mem_filtrationLattice hx)
  rw [mem_comap, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul] at hmem
  exact (zpow_neg_tmul_mem_filtrationLattice_iff hϖ hϖu hG).mp hmem

/-- `Fil⁰ (B ⊗ D)` is an order embedding of decreasing filtrations. -/
theorem filtrationLattice_le_filtrationLattice_iff [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) {F' : ℤ → Submodule K D} (hF' : Antitone F') :
    filtrationLattice B ϖ F ≤ filtrationLattice B ϖ F' ↔ F ≤ F' := by
  refine ⟨fun h i x hx ↦ (zpow_neg_tmul_mem_filtrationLattice_iff hϖ hϖu hF').mp
    (h (zpow_neg_tmul_mem_filtrationLattice hx)), filtrationLattice_mono⟩

/-- A decreasing filtration is determined by its lattice `Fil⁰ (B ⊗ D)`. -/
theorem filtrationLattice_inj [FaithfulSMul A B] (hϖ : ϖ ≠ 0) (hϖu : ¬IsUnit ϖ)
    {F' : ℤ → Submodule K D} (hF : Antitone F) (hF' : Antitone F') :
    filtrationLattice B ϖ F = filtrationLattice B ϖ F' ↔ F = F' := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · exact (filtrationLattice_le_filtrationLattice_iff hϖ hϖu hF').mp h.le
  · exact (filtrationLattice_le_filtrationLattice_iff hϖ hϖu hF).mp h.ge

/-! ### Coordinates in an adapted basis -/

section Basis

variable {ι : Type*} (b : Basis ι K D) (h : ι → ℤ)

omit [Algebra K A] [IsScalarTower K A B] in
/-- The `B`-basis `t^(-h k) ⊗ b k` of `B ⊗[K] D` attached to a basis `b` of `D` with jumps `h`. -/
private noncomputable def adaptedBasis [FaithfulSMul A B] (hϖ : ϖ ≠ 0) : Basis ι B (B ⊗[K] D) :=
  (b.baseChange B).isUnitSMul fun k ↦ isUnit_iff_ne_zero.mpr <| zpow_ne_zero (-h k) <|
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ

omit [Algebra K A] [IsScalarTower K A B] in
private theorem adaptedBasis_apply [FaithfulSMul A B] (hϖ : ϖ ≠ 0) (k : ι) :
    adaptedBasis b h hϖ k = (algebraMap A B ϖ ^ (-h k)) ⊗ₜ[K] b k := by
  simp [adaptedBasis, Basis.isUnitSMul_apply, smul_tmul']

omit [Algebra K A] [IsScalarTower K A B] in
private theorem adaptedBasis_repr [FaithfulSMul A B] (hϖ : ϖ ≠ 0) (y : B ⊗[K] D) (k : ι) :
    (adaptedBasis b h hϖ).repr y k = algebraMap A B ϖ ^ h k * (b.baseChange B).repr y k := by
  rw [adaptedBasis, Basis.repr_isUnitSMul, Units.smul_def, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, zpow_neg, inv_inv, smul_eq_mul]

variable {b h}

omit [Algebra K A] [IsScalarTower K A B] in
/-- In a basis adapted to `F` with jumps `h`, the basis vector `b k` lies in `F (h k)`. -/
private theorem basis_mem_of_adapted (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0)
    (k : ι) : b k ∈ F (h k) :=
  (hb _ _).mpr fun k' hk' ↦ by
    rw [b.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hk'

/-- In a basis adapted to `F`, `Fil⁰ (B ⊗ D)` is the `A`-span of `adaptedBasis`. -/
private theorem filtrationLattice_eq_span_adaptedBasis [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0) :
    filtrationLattice B ϖ F = span A (Set.range (adaptedBasis b h hϖ)) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  refine le_antisymm (filtrationLattice_le_iff.mpr fun i x hx ↦ ?_) (span_le.mpr ?_)
  · -- The `k`-th coordinate of `t⁻ⁱ ⊗ x` in `adaptedBasis` is `t^(h k - i) xₖ`.
    rw [Basis.mem_span_iff_repr_mem]
    intro k
    rw [adaptedBasis_repr, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_left_comm,
      ← zpow_add₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ),
      mul_comm]
    by_cases hk : h k < i
    · simp [(hb i x).mp hx k hk]
    · exact mem_one.mp (zpow_mul_algebraMap_mem_one (show 0 ≤ h k + -i by omega) _)
  · rintro _ ⟨k, rfl⟩
    rw [adaptedBasis_apply]
    exact zpow_neg_tmul_mem_filtrationLattice (basis_mem_of_adapted hb k)

/-- In a basis `b` adapted to `F` with jumps `h`, that is `x ∈ F i` exactly when the coordinates
of `x` of jump less than `i` vanish, `Fil⁰ (B ⊗ D)` is the `A`-span of the vectors
`t^(-h k) ⊗ b k`. -/
theorem filtrationLattice_eq_span_of_basis [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0) :
    filtrationLattice B ϖ F =
      span A (Set.range fun k ↦ (algebraMap A B ϖ ^ (-h k)) ⊗ₜ[K] b k) := by
  rw [filtrationLattice_eq_span_adaptedBasis hϖ hb, ← funext (adaptedBasis_apply b h hϖ)]

/-- **Coordinates of the lattice.** In a basis `b` adapted to `F` with jumps `h`, a vector of
`B ⊗[K] D` lies in `Fil⁰ (B ⊗ D)` exactly when, for each `k`, its `k`-th coordinate times
`t^(h k)` lies in `A`. -/
theorem mem_filtrationLattice_iff_of_basis [FaithfulSMul A B] (hϖ : ϖ ≠ 0)
    (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0) (y : B ⊗[K] D) :
    y ∈ filtrationLattice B ϖ F ↔
      ∀ k, algebraMap A B ϖ ^ h k * (b.baseChange B).repr y k ∈ (1 : Submodule A B) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  rw [filtrationLattice_eq_span_adaptedBasis hϖ hb, Basis.mem_span_iff_repr_mem]
  simp only [adaptedBasis_repr, mem_one, Set.mem_range]

end Basis

/-! ### Free full lattices -/

section FiniteDimensional

variable [FiniteDimensional K D] [FaithfulSMul A B]

/-- For `ϖ ≠ 0`, the lattice `Fil⁰ (B ⊗ D)` of an exhaustive and separated decreasing filtration
of a finite-dimensional space is a full `A`-lattice in `B ⊗[K] D`. -/
theorem isFullLattice_filtrationLattice (hϖ : ϖ ≠ 0) (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsep : ⨅ i, F i = ⊥) : (filtrationLattice B ϖ F).IsFullLattice B := by
  obtain ⟨b, h, hb⟩ := exists_basis_jump_of_antitone F hF hex hsep
  rw [filtrationLattice_eq_span_adaptedBasis hϖ hb]
  infer_instance

/-- For `ϖ ≠ 0`, the lattice `Fil⁰ (B ⊗ D)` of an exhaustive and separated decreasing filtration
of a finite-dimensional space is a free `A`-module. -/
theorem free_filtrationLattice (hϖ : ϖ ≠ 0) (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsep : ⨅ i, F i = ⊥) : Module.Free A (filtrationLattice B ϖ F) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  obtain ⟨b, h, hb⟩ := exists_basis_jump_of_antitone F hF hex hsep
  have : Module.IsTorsionFree A B := inferInstance
  rw [filtrationLattice_eq_span_adaptedBasis hϖ hb]
  -- The ambient types are given so that the `Basis` instances unify without unfolding.
  exact .of_basis (Basis.restrictScalars (S := B) (M := B ⊗[K] D) A (adaptedBasis b h hϖ))

/-! ### Duality -/

omit [FiniteDimensional K D] in
/-- Scalar-extended evaluation of a coordinate form of a basis is the corresponding coordinate
in the scalar-extended basis. -/
private theorem baseChange_coord_apply {ι : Type*} (b : Basis ι K D) (k : ι) (x : B ⊗[K] D) :
    Module.Dual.baseChange B (b.coord k) x = (b.baseChange B).repr x k := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, FunLike.coe_add, Pi.add_apply, hx, hy]

omit [FiniteDimensional K D] in
/-- Scalar-extended evaluation in coordinates: `⟨y, x⟩ = ∑ₖ yₖ xₖ` for the coordinates of `y`
in the dual basis and of `x` in the basis. -/
private theorem baseChangeEvaluation_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Basis ι K D) (y : B ⊗[K] Module.Dual K D) (x : B ⊗[K] D) :
    baseChangeEvaluation y x =
      ∑ k, (b.dualBasis.baseChange B).repr y k * (b.baseChange B).repr x k := by
  conv_lhs => rw [← (b.dualBasis.baseChange B).sum_repr y]
  simp [Module.Dual.baseChangeEvaluation_tmul_eq_smul, Basis.baseChange_apply,
    baseChange_coord_apply]

/-- **The lattice of the dual filtration.** For `ϖ ≠ 0` and an exhaustive and separated
decreasing filtration `F` of a finite-dimensional space `D`, a vector `y` of `B ⊗[K] D^∨` lies in
the lattice of the dual filtration `Fil^j D^∨ = (F (1 - j))^⊥` exactly when its scalar-extended
pairing with every vector of `Fil⁰ (B ⊗ D)` lies in `A`. -/
theorem mem_filtrationLattice_dualAnnihilator_iff (hϖ : ϖ ≠ 0) (hF : Antitone F)
    (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥) (y : B ⊗[K] Module.Dual K D) :
    y ∈ filtrationLattice B ϖ (fun j ↦ (F (1 - j)).dualAnnihilator) ↔
      ∀ x ∈ filtrationLattice B ϖ F, baseChangeEvaluation y x ∈ (1 : Submodule A B) := by
  have ht : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ
  obtain ⟨b, h, hb⟩ := exists_basis_jump_of_antitone F hF hex hsep
  -- The dual basis is adapted to the dual filtration, with jumps `-h`.
  have hb' : ∀ i (μ : Module.Dual K D), μ ∈ (F (1 - i)).dualAnnihilator ↔
      ∀ k, -h k < i → b.dualBasis.repr μ k = 0 := by
    intro i μ
    simp only [mem_dualAnnihilator, Basis.dualBasis_repr]
    refine ⟨fun hμ k hk ↦ hμ _ (hF (by omega) (basis_mem_of_adapted hb k)), fun hμ x hx ↦ ?_⟩
    rw [← b.sum_repr x, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hk : h k < 1 - i
    · simp [(hb _ x).mp hx k hk]
    · simp [hμ k (by omega)]
  rw [mem_filtrationLattice_iff_of_basis hϖ hb']
  constructor
  · -- Write `⟨y, x⟩ = ∑ₖ (t^(-h k) yₖ) (t^(h k) xₖ)`, a sum of products of elements of `A`.
    intro hy x hx
    rw [mem_filtrationLattice_iff_of_basis hϖ hb] at hx
    rw [baseChangeEvaluation_eq_sum b]
    refine sum_mem fun k _ ↦ ?_
    obtain ⟨a, ha⟩ := mem_one.mp (hy k)
    obtain ⟨a', ha'⟩ := mem_one.mp (hx k)
    refine mem_one.mpr ⟨a * a', ?_⟩
    rw [map_mul, ha, ha']
    calc algebraMap A B ϖ ^ (-h k) * (b.dualBasis.baseChange B).repr y k *
          (algebraMap A B ϖ ^ h k * (b.baseChange B).repr x k) =
        algebraMap A B ϖ ^ (-h k + h k) *
          ((b.dualBasis.baseChange B).repr y k * (b.baseChange B).repr x k) := by
          rw [zpow_add₀ ht]
          ring
      _ = _ := by simp
  · -- Pair `y` with the lattice vector `t^(-h k) ⊗ b k`.
    intro hy k
    have := hy _ (zpow_neg_tmul_mem_filtrationLattice (basis_mem_of_adapted hb k))
    rw [baseChangeEvaluation_eq_sum b, Finset.sum_eq_single k] at this
    · simpa [mul_comm] using this
    · intro k' _ hk'
      simp [hk'.symm]
    · simp

end FiniteDimensional

end TauCeti
