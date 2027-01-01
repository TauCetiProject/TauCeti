/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Pairing
public import TauCeti.NumberTheory.ModularForms.Integral.CharDefinedOver
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.NumberTheory.ModularForms.Integral.CoefficientModule
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.Idempotents.Module

/-!
# The `q`-integral lattice of cusp forms with a character

Let `O` be a subring of `ℂ` and `χ` a character of `(ℤ/N)ˣ`. The forms in `S_k(N, χ)` whose
`q`-expansion coefficients at `∞` all lie in `O` form an `O`-submodule
`TauCeti.CuspForm.charIntegral O k χ` of `S_k(Γ₁(N))`. For `O` the local ring of a number field
`K ⊆ ℂ` at a finite place `λ`, this is the `q`-integral lattice `L_q` of Deligne–Serre (§2.7), whose
reduction modulo `λ` carries the residual eigenvectors to which the Deligne–Serre lifting lemma is
applied. The place may divide the level.

This file shows that it is a lattice of the expected kind, with properties of the actual
coefficient submodule rather than conditions imposed on a lattice constructor.

* **Finiteness.** By the Sturm bound the coefficients below a fixed index embed it into finitely
  many copies of `O`, compatibly with an embedding of `S_k(Γ₁(N))` into finitely many copies of
  `ℂ`. So over a noetherian `O` it is a lattice in the sense of `Submodule.IsLattice`, and over a
  principal ideal ring, such as a local ring of a number field at a finite place, it is free of
  finite rank.
* **Spanning.** If every element of `K` lands in `O` after multiplication by some nonzero element
  of `O`, then for every form `f` of character `χ` defined over `K`, some nonzero `d ∈ O` has
  `d • f` in the lattice: its coefficients generate a finitely generated abelian group
  (`CuspForm.fg_span_range_qExpansion_coeff`), and a common denominator of finitely many
  generators clears them all (`Submodule.FG.exists_smul_mem_of_le_saturation`). If moreover
  `O ⊆ K`, the lattice spans over `K` the forms of character `χ` defined over `K`
  (`TauCeti.CuspForm.charDefinedOver`). If `χ` takes its values in `K`, the lattice spans
  `S_k(N, χ)` over `ℂ`, and its rank over `O` is the dimension of `S_k(N, χ)`.
* **Hecke stability.** If `χ` takes its values in `O`, the divisor-sum formula for the coefficients
  of `T_n f` shows that every `T_n` preserves the lattice, including `U_ℓ` at primes `ℓ` dividing
  the level. The operators restrict to pairwise commuting `O`-linear endomorphisms.
* **Saturation.** A form in the lattice whose coefficients are all divisible by `c ∈ O` is `c` times
  a form in the lattice. So the `q`-expansion maps the reduction of the lattice modulo `c`
  injectively to the power series over `O` modulo `c`.

## Main definitions

* `TauCeti.CuspForm.charIntegral O k χ`: the forms in `S_k(N, χ)` with coefficients in `O`.
* `TauCeti.CuspForm.qExpansionCharIntegralₗ O k χ`: their `q`-expansion, as an `O`-linear map to
  the power series over `O`.
* `TauCeti.CuspForm.heckeTCharIntegral O k χ hχ n`: the operator `T_n` on them.

## Main results

* `TauCeti.CuspForm.isLattice_charIntegral`, `TauCeti.CuspForm.free_charIntegral`: finiteness
  and freeness.
* `TauCeti.CuspForm.exists_smul_mem_charIntegral`: clearing the denominators of a form defined over
  `K`.
* `TauCeti.CuspForm.span_charIntegral_eq_charDefinedOver`,
  `TauCeti.CuspForm.span_charIntegral_eq_cuspFormCharSpace`,
  `TauCeti.CuspForm.finrank_charIntegral`: spanning and rank.
* `TauCeti.CuspForm.qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem`,
  `TauCeti.CuspForm.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_charIntegral`,
  `TauCeti.CuspForm.commute_heckeTCharIntegral`: Hecke stability of a coefficient module and of the
  forms with coefficients in `O`, and commutation of the restricted operators.
* `TauCeti.CuspForm.comap_qExpansionCharIntegralₗ_smul_top`,
  `TauCeti.CuspForm.mapQ_qExpansionCharIntegralₗ_injective`: saturation, and injectivity of the
  reduced `q`-expansion on the reduction of the lattice.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §§2.6–2.7.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §1.7.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 Module

open scoped MatrixGroups Pointwise

namespace TauCeti.CuspForm

variable {N : ℕ} (O : Subring ℂ) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

/-- The cusp forms of weight `k` and character `χ` on `Γ₁(N)` whose `q`-expansion coefficients at
`∞` all lie in the subring `O` of `ℂ`, as an `O`-submodule of `S_k(Γ₁(N))`. -/
def charIntegral : Submodule O (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  carrier := {f | f ∈ cuspFormCharSpace k χ ∧ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ O}
  add_mem' {f g} hf hg := ⟨add_mem hf.1 hg.1, fun n ↦ by
    simpa [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N)] using
      add_mem (hf.2 n) (hg.2 n)⟩
  zero_mem' := ⟨zero_mem _, fun n ↦ by simp [qExpansion_zero]⟩
  smul_mem' c f hf := ⟨(cuspFormCharSpace k χ).smul_of_tower_mem c hf.1, fun n ↦ by
    rw [FunLike.coe_smul, _root_.CuspForm.qExpansion_one_coeff_subring_smul_Gamma1_map]
    exact mul_mem c.property (hf.2 n)⟩

variable {O k χ}

/-- Membership in `charIntegral`: the form has character `χ` and its coefficients at `∞` lie
in `O`. -/
@[simp]
theorem mem_charIntegral_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ charIntegral O k χ ↔ f ∈ cuspFormCharSpace k χ ∧ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ O :=
  Iff.rfl

/-- A form of character `χ` with coefficients in `O` is defined over every subfield `K` of `ℂ`
containing `O`. -/
theorem mem_charDefinedOver_of_mem_charIntegral {K : IntermediateField ℚ ℂ}
    (hO : ∀ x ∈ O, x ∈ K) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ charIntegral O k χ) : f ∈ charDefinedOver K k χ :=
  mem_charDefinedOver_iff.mpr ⟨mem_definedOver_iff.mpr fun n ↦ hO _ (hf.2 n), hf.1⟩

variable (O k χ) in
/-- The inclusion of the forms of character `χ` with coefficients in `O` into `S_k(N, χ)`. -/
def charIntegralInclusion : charIntegral O k χ →ₗ[O] cuspFormCharSpace k χ :=
  Submodule.inclusion (p := charIntegral O k χ) (p' := (cuspFormCharSpace k χ).restrictScalars O)
    fun _ hf ↦ (mem_charIntegral_iff.mp hf).1

/-- The inclusion into `S_k(N, χ)` does not change the underlying cusp form. -/
@[simp]
theorem coe_charIntegralInclusion_apply (f : charIntegral O k χ) :
    (charIntegralInclusion O k χ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = f :=
  Submodule.coe_inclusion _ f

/-- The inclusion into `S_k(N, χ)` is injective. -/
theorem charIntegralInclusion_injective : Function.Injective (charIntegralInclusion O k χ) :=
  Submodule.inclusion_injective _

section QExpansion

variable (O k χ) in
/-- The `q`-expansion at `∞` of a form in `charIntegral O k χ`, as a power series over `O`. -/
def qExpansionCharIntegralₗ : charIntegral O k χ →ₗ[O] PowerSeries O where
  toFun f := (qExpansion 1 f.val).toSubring O f.property.2
  map_add' f g := by
    ext n
    simp [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N)]
  map_smul' c f := by
    ext n
    simp

/-- The coefficients of `qExpansionCharIntegralₗ O k χ f` are those of the `q`-expansion of `f`. -/
@[simp]
theorem coe_coeff_qExpansionCharIntegralₗ_apply (f : charIntegral O k χ) (n : ℕ) :
    ((qExpansionCharIntegralₗ O k χ f).coeff n : ℂ) = (qExpansion 1 f.val).coeff n :=
  PowerSeries.coeff_toSubring _ _ _

/-- Mapped to `ℂ`, `qExpansionCharIntegralₗ O k χ f` is the `q`-expansion of `f`. -/
@[simp]
theorem map_qExpansionCharIntegralₗ_apply (f : charIntegral O k χ) :
    PowerSeries.map O.subtype (qExpansionCharIntegralₗ O k χ f) = qExpansion 1 f.val :=
  PowerSeries.map_toSubring _ _ _

/-- The `q`-expansion of a form in `charIntegral O k χ` determines the form. -/
theorem qExpansionCharIntegralₗ_injective : Function.Injective (qExpansionCharIntegralₗ O k χ) :=
  fun f g h ↦ Subtype.ext <| DFunLike.coe_injective <|
    ModularFormClass.coe_eq_of_qExpansion_eq one_pos (one_mem_strictPeriods_Gamma1_map N)
      (one_mem_strictPeriods_Gamma1_map N) <| by
        rw [← map_qExpansionCharIntegralₗ_apply, ← map_qExpansionCharIntegralₗ_apply, h]

end QExpansion

section Lattice

variable [NeZero N]

/-- The coefficients of a form in `charIntegral O k χ` up to the Sturm bound, as elements of `O`. -/
private def sturmCoeffsCharIntegral :
    charIntegral O k χ →ₗ[O] Fin (ModularForm.sturmBound ((Gamma1 N).map (mapGL ℝ)) k) → O :=
  LinearMap.pi fun i ↦ PowerSeries.coeff (i.val + 1) ∘ₗ qExpansionCharIntegralₗ O k χ

private theorem sturmCoeffsCharIntegral_injective :
    Function.Injective (sturmCoeffsCharIntegral (O := O) (k := k) (χ := χ)) :=
  fun f g h ↦ Subtype.ext <| CuspForm.sturmCoeffsₗ_injective <| funext fun i ↦ by
    simpa [sturmCoeffsCharIntegral, CuspForm.sturmCoeffsₗ_apply, strictWidthInfty_Gamma1] using
      congrArg (fun F ↦ (F i : ℂ)) h

/-- A set of forms of character `χ` with coefficients in `O` that is linearly independent over `O`
is linearly independent over `ℂ`. -/
theorem linearIndepOn_of_subset_charIntegral {s : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hs : s ⊆ charIntegral O k χ) (hli : LinearIndepOn O id s) : LinearIndepOn ℂ id s :=
  linearIndependent_of_forall_qExpansion_coeff_mem (fun x n ↦ by
    rw [strictWidthInfty_Gamma1]
    exact (mem_charIntegral_iff.mp (hs x.property)).2 n) hli

/-- Over a noetherian subring `O` of `ℂ`, the forms of character `χ` with coefficients in `O`
form a lattice in `S_k(Γ₁(N))`: a finitely generated `O`-module whose `O`-linearly independent
subsets are `ℂ`-linearly independent. -/
instance isLattice_charIntegral [IsNoetherianRing O] : (charIntegral O k χ).IsLattice ℂ where
  fg := Module.Finite.iff_fg.mp <|
    Module.Finite.of_injective _ sturmCoeffsCharIntegral_injective
  linearIndepOn _ hs hli := linearIndepOn_of_subset_charIntegral hs hli

/-- Over a noetherian subring `O` of `ℂ`, the forms of character `χ` with coefficients in `O`
form a finitely generated `O`-module. -/
instance finite_charIntegral [IsNoetherianRing O] : Module.Finite O (charIntegral O k χ) :=
  Submodule.IsLattice.finite ℂ _

/-- Over a principal ideal subring `O` of `ℂ`, such as the local ring of a number field at a
finite place, the forms of character `χ` with coefficients in `O` form a free `O`-module of finite
rank. -/
instance free_charIntegral [IsPrincipalIdealRing O] : Module.Free O (charIntegral O k χ) :=
  Submodule.IsLattice.free ℂ _

end Lattice

section Span

variable {K : IntermediateField ℚ ℂ}

/-- **Bounded denominators.** If every element of `K` lands in `O` after multiplication by some
nonzero element of `O`, then for every form `f` of character `χ` defined over `K`, some nonzero
`d ∈ O` has `d • f` in `charIntegral O k χ`. -/
theorem exists_smul_mem_charIntegral [NeZero N] (hK : ∀ x ∈ K, ∃ d ∈ O, d ≠ 0 ∧ d * x ∈ O)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ charDefinedOver K k χ) :
    ∃ d : O, d ≠ 0 ∧ d • f ∈ charIntegral O k χ := by
  -- the `O`-span of the coefficients is finitely generated
  obtain ⟨t, ht⟩ := f.fg_span_range_qExpansion_coeff
  have hfg : (Submodule.span O (Set.range fun n ↦ (qExpansion 1 f).coeff n)).FG :=
    ⟨t, by rw [← Submodule.span_span_of_tower ℤ, ht, Submodule.span_span_of_tower]⟩
  -- and lies in the saturation of `O` by its nonzero elements
  obtain ⟨d, hd, hdO⟩ := hfg.exists_smul_mem_of_le_saturation (M := nonZeroDivisors O)
    (Q := 1) <| Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun n ↦ by
      obtain ⟨d, hdO, hd0, hdx⟩ :=
        hK _ (mem_definedOver_iff.mp (mem_charDefinedOver_iff.mp hf).1 n)
      exact Submodule.mem_saturation_iff.mpr ⟨⟨d, hdO⟩,
        mem_nonZeroDivisors_of_ne_zero (by simpa using hd0),
        Subring.mem_one_submodule_iff.mpr (by simpa [Subring.smul_def] using hdx)⟩
  refine ⟨d, nonZeroDivisors.ne_zero hd,
    (cuspFormCharSpace k χ).smul_of_tower_mem _ (mem_charDefinedOver_iff.mp hf).2, fun n ↦ ?_⟩
  simpa [Subring.smul_def] using
    Subring.mem_one_submodule_iff.mp (hdO _ (Submodule.subset_span ⟨n, rfl⟩))

/-- **The `O`-structure on the forms defined over `K`.** If `O ⊆ K` and every element of `K` lands
in `O` after multiplication by some nonzero element of `O`, the forms of character `χ` with
coefficients in `O` span over `K` the forms of character `χ` defined over `K`. -/
theorem span_charIntegral_eq_charDefinedOver [NeZero N] (hO : ∀ x ∈ O, x ∈ K)
    (hK : ∀ x ∈ K, ∃ d ∈ O, d ≠ 0 ∧ d * x ∈ O) :
    Submodule.span K (charIntegral O k χ : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      charDefinedOver K k χ := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦
    mem_charDefinedOver_of_mem_charIntegral hO hf) fun f hf ↦ ?_
  obtain ⟨d, hd0, hdf⟩ := exists_smul_mem_charIntegral hK hf
  have hd : (⟨d, hO _ d.property⟩ : K) ≠ 0 := fun h ↦
    hd0 (by simpa using congrArg ((↑) : K → ℂ) h)
  exact (Submodule.smul_mem_iff _ hd).mp (Submodule.subset_span hdf)

/-- If every element of `K` lands in `O` after multiplication by some nonzero element of `O` and
`χ` takes its values in `K`, the forms of character `χ` with coefficients in `O` span `S_k(N, χ)`
over `ℂ`. -/
theorem span_charIntegral_eq_cuspFormCharSpace [NeZero N]
    (hK : ∀ x ∈ K, ∃ d ∈ O, d ≠ 0 ∧ d * x ∈ O) (hχ : ∀ u, (χ u : ℂ) ∈ K) :
    Submodule.span ℂ (charIntegral O k χ : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      cuspFormCharSpace k χ := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ (mem_charIntegral_iff.mp hf).1) ?_
  rw [← span_charDefinedOver hχ]
  refine Submodule.span_le.mpr fun f hf ↦ ?_
  obtain ⟨d, hd0, hdf⟩ := exists_smul_mem_charIntegral hK hf
  have hd : (d : ℂ) ≠ 0 := by simpa using hd0
  exact (Submodule.smul_mem_iff _ hd).mp (Submodule.subset_span hdf)

/-- **The rank of the `q`-integral lattice.** If every element of `K` lands in `O` after
multiplication by some nonzero element of `O` and `χ` takes its values in `K`, then the rank over
`O` of the forms of character `χ` with coefficients in `O` is the dimension of `S_k(N, χ)` over
`ℂ`. -/
theorem finrank_charIntegral [NeZero N]
    (hK : ∀ x ∈ K, ∃ d ∈ O, d ≠ 0 ∧ d * x ∈ O) (hχ : ∀ u, (χ u : ℂ) ∈ K) :
    finrank O (charIntegral O k χ) = finrank ℂ (cuspFormCharSpace k χ) := by
  rw [← span_charIntegral_eq_cuspFormCharSpace hK hχ,
    Submodule.finrank_span_eq_finrank_of_linearIndepOn]
  exact fun _ ↦ linearIndepOn_of_subset_charIntegral

end Span

section Hecke

variable [NeZero N]

/-- **Hecke stability of a coefficient module.** Let `M` be a module over a ring `S` inside `ℂ`,
where the image of `S` in `ℂ` contains the values of `χ`. Every operator `T_n`, including those at
indices sharing a factor with the level, preserves the forms of character `χ` all of whose
coefficients lie in `M`. -/
theorem qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem {S : Type*}
    [CommRing S] [Algebra S ℂ] {M : Submodule S ℂ} (hχ : ∀ u, (χ u : ℂ) ∈ (algebraMap S ℂ).range)
    (n : ℕ) {f : cuspFormCharSpace k χ} (hf : ∀ m, (qExpansion 1 f.val).coeff m ∈ M) (m : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f).val).coeff m ∈
      M := by
  obtain rfl | hn := eq_or_ne n 0
  · simpa using hf m
  rcases le_or_gt k 0 with hk | hk
  · -- in weight `k ≤ 0` every cusp form vanishes
    have h0 : (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f).val = 0 :=
      DFunLike.coe_injective <|
        (_root_.CuspForm.coe_eq_zero_of_weight_nonpos hk _).trans FunLike.coe_zero.symm
    rw [h0]
    simp [qExpansion_zero]
  rw [qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  -- the coefficient `χ(d) d^(k-1)` lies in the image of `S`
  obtain ⟨s, hs⟩ : (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d * (d : ℂ) ^ (k - 1) ∈
      (algebraMap S ℂ).range := by
    refine mul_mem (MulChar.apply_mem_of_forall_unit _ _ (fun u ↦ ?_) _) ?_
    · rw [MulChar.ofUnitHom_coe]
      exact hχ u
    · rw [hj, zpow_natCast]
      exact pow_mem (natCast_mem _ d) j
  rw [← hs, ← Algebra.smul_def]
  exact M.smul_mem s (hf _)

/-- **Hecke stability.** If `χ` takes its values in `O`, every operator `T_n`, including those at
indices sharing a factor with the level, preserves the forms of character `χ` with coefficients in
`O`. -/
theorem heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_charIntegral
    (hχ : ∀ u, (χ u : ℂ) ∈ O) (n : ℕ) {f : cuspFormCharSpace k χ}
    (hf : f.val ∈ charIntegral O k χ) :
    (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f).val ∈ charIntegral O k χ :=
  ⟨Subtype.property _, fun m ↦ Subring.mem_one_submodule_iff.1 <|
    qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem
      (fun u ↦ ⟨⟨_, hχ u⟩, rfl⟩) n (fun m ↦ Subring.mem_one_submodule_iff.2 (hf.2 m)) m⟩

variable (O k χ) in
/-- The operator `T_n` on the forms of character `χ` with coefficients in `O`, when `χ` takes its
values in `O`. -/
def heckeTCharIntegral (hχ : ∀ u, (χ u : ℂ) ∈ O) (n : ℕ) : Module.End O (charIntegral O k χ) :=
  LinearMap.codRestrict _
    (((cuspFormCharSpace k χ).subtype ∘ₗ
      heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n)).restrictScalars O ∘ₗ
        charIntegralInclusion O k χ)
    fun f ↦ heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_charIntegral hχ n <| by
      rw [coe_charIntegralInclusion_apply]
      exact f.property

/-- The cusp form underlying `T_n f`. -/
@[simp]
theorem coe_heckeTCharIntegral_apply (hχ : ∀ u, (χ u : ℂ) ∈ O) (n : ℕ) (f : charIntegral O k χ) :
    (heckeTCharIntegral O k χ hχ n f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) (charIntegralInclusion O k χ f) :=
  LinearMap.codRestrict_apply _ _ f

/-- The inclusion into `S_k(N, χ)` commutes with `T_n`. -/
@[simp]
theorem charIntegralInclusion_heckeTCharIntegral_apply (hχ : ∀ u, (χ u : ℂ) ∈ O) (n : ℕ)
    (f : charIntegral O k χ) :
    charIntegralInclusion O k χ (heckeTCharIntegral O k χ hχ n f) =
      heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) (charIntegralInclusion O k χ f) :=
  Subtype.ext <| (coe_charIntegralInclusion_apply _).trans (coe_heckeTCharIntegral_apply hχ n f)

/-- At the index `0` the operator is the identity. -/
@[simp]
theorem heckeTCharIntegral_zero (hχ : ∀ u, (χ u : ℂ) ∈ O) : heckeTCharIntegral O k χ hχ 0 = 1 :=
  LinearMap.ext fun f ↦ charIntegralInclusion_injective (by simp)

/-- `T₁` is the identity. -/
@[simp]
theorem heckeTCharIntegral_one (hχ : ∀ u, (χ u : ℂ) ∈ O) : heckeTCharIntegral O k χ hχ 1 = 1 :=
  LinearMap.ext fun f ↦ charIntegralInclusion_injective (by simp)

/-- The operators `T_n` on the forms of character `χ` with coefficients in `O` commute. -/
theorem commute_heckeTCharIntegral (hχ : ∀ u, (χ u : ℂ) ∈ O) (m n : ℕ) :
    Commute (heckeTCharIntegral O k χ hχ m) (heckeTCharIntegral O k χ hχ n) := by
  refine LinearMap.ext fun f ↦ charIntegralInclusion_injective ?_
  have hmem := heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_cuspCharHeckeAlgebra k χ
  simpa using congr($(setLike_mul_comm (hmem m) (hmem n)) (charIntegralInclusion O k χ f))

end Hecke

section Saturation

/-- **The `q`-integral lattice is saturated.** For `c ∈ O`, a form in `charIntegral O k χ` is `c`
times a form in `charIntegral O k χ` exactly when its `q`-expansion is `c` times a power series
over `O`, that is, when all its coefficients are divisible by `c` in `O`. -/
theorem comap_qExpansionCharIntegralₗ_smul_top (c : O) :
    (c • ⊤ : Submodule O (PowerSeries O)).comap (qExpansionCharIntegralₗ O k χ) = c • ⊤ := by
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · obtain rfl | hc := eq_or_ne c 0
    · have hf0 : qExpansionCharIntegralₗ O k χ f = 0 := by simpa using hf
      rw [← map_zero (qExpansionCharIntegralₗ O k χ)] at hf0
      simp [qExpansionCharIntegralₗ_injective hf0]
    obtain ⟨G, -, hG⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hf
    have hc' : (c : ℂ) ≠ 0 := by simpa using hc
    have hcoeff (n : ℕ) : (qExpansion 1 f.val).coeff n = c * G.coeff n := by
      rw [← coe_coeff_qExpansionCharIntegralₗ_apply, ← hG]
      simp
    let g : charIntegral O k χ := ⟨(c : ℂ)⁻¹ • f.val,
      (cuspFormCharSpace k χ).smul_mem _ (mem_charIntegral_iff.mp f.property).1, fun n ↦ by
        rw [FunLike.coe_smul, _root_.CuspForm.qExpansion_one_coeff_smul_Gamma1_map, hcoeff,
          inv_mul_cancel_left₀ hc']
        exact (G.coeff n).property⟩
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨g, trivial, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, Subring.smul_def]
    exact smul_inv_smul₀ hc' _
  · exact TauCeti.smul_top_le_comap_smul_top O c (qExpansionCharIntegralₗ O k χ)

/-- **Reduction of the `q`-integral lattice.** For `c ∈ O`, the `q`-expansion induces an injective
map from the reduction of `charIntegral O k χ` modulo `c` to the power series over `O` modulo `c`.
So an element of the reduction of the lattice is determined by its reduced `q`-expansion. -/
theorem mapQ_qExpansionCharIntegralₗ_injective (c : O) :
    Function.Injective ((c • ⊤ : Submodule O (charIntegral O k χ)).mapQ
      (c • ⊤ : Submodule O (PowerSeries O)) (qExpansionCharIntegralₗ O k χ)
      (comap_qExpansionCharIntegralₗ_smul_top c).ge) :=
  (Submodule.mapQ_injective_iff _ _ _ _).mpr (comap_qExpansionCharIntegralₗ_smul_top c).le

end Saturation

end TauCeti.CuspForm
