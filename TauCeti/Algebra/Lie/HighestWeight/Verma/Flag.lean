/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Basic
public import TauCeti.Algebra.Module.Filtration.Factors
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.Algebra.Lie.HighestWeight.Verma.Induced
import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Decomposition
import TauCeti.Algebra.Module.Filtration.PrimaryComponent
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.RightFree
import TauCeti.LinearAlgebra.Basis.QuotientSpan
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact

/-!
# Verma flags

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, a base `b` of its root system and the
corresponding Borel subalgebra `𝔟`. A **Verma flag** of a `U(L)`-module, also called a standard
filtration, is a finite filtration by submodules whose successive quotients are Verma modules.

This file proves that the modules induced from `𝔟` have Verma flags. If a `U(𝔟)`-module `E` has a
finite basis of weight vectors, of weights `μ i`, then `U(L) ⊗_{U(𝔟)} E` has a Verma flag with one
factor `M(μ i)` for each basis vector. So the number of factors `M(χ)` is the dimension of the
weight space `E_χ`. Nothing is assumed about the action of the positive nilradical on `E`.

The induced module is the extension of scalars `TauCeti.BalancedExtension` along `U(𝔟) → U(L)`. It
is exact in `E`, since `U(L)` is a free right `U(𝔟)`-module, and it sends the one-dimensional module
of weight `lam` to `M(lam)`. A basis vector of maximal weight spans a submodule of `E`, so the flag
is built by induction on the dimension of `E`.

Verma flags pass to the generalized eigenspaces of the centre `Z(U(L))`. The centre acts on `M(lam)`
through the central character `chi_lam`, and the kernels of distinct characters are coprime maximal
ideals of `Z(U(L))`. So for a character `χ`, the generalized eigenspace `M_χ` of a module `M` with a
Verma flag, a `U(L)`-submodule, has a filtration whose factors are the factors `M(lam)` of the flag
of `M` with `chi_lam = χ`: the intersection of the flag of `M` with `M_χ`
(`Submodule.HasFiltrationFactors.inf_primaryComponent`).

## Main definitions

* `TauCeti.HasVermaFlag`: a `U(L)`-module has a Verma flag with factors `M(lam)`, for `lam` in a
  multiset of weights.

## Main results

* `Module.Basis.hasVermaFlag_balancedExtension`: the Verma flag of the module induced from a
  `U(𝔟)`-module with a finite basis of weight vectors.
* `TauCeti.exists_hasVermaFlag_balancedExtension`: for a finite-dimensional `U(𝔟)`-module which is
  the sum of its weight spaces, the Verma module `M(χ)` occurs `dim E_χ` times.
* `TauCeti.HasVermaFlag.iSup_generalizedCharacter_eq_top`: a module with a Verma flag is the sum of
  the generalized eigenspaces of the centre.
* `TauCeti.HasVermaFlag.hasFiltrationFactors_generalizedCharacter`: the generalized eigenspace `M_χ`
  has a filtration whose factors are the factors `M(lam)` of the flag of `M` with `chi_lam = χ`, and
  `TauCeti.HasVermaFlag.hasFiltrationFactors_generalizedCharacter_subtype`, the same for a flag
  indexed by a finite type.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§3.6–3.7.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open LieAlgebra LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

local notation "U" => _root_.UniversalEnvelopingAlgebra K L
local notation "Φ" => RingHomClass.toRingHom
  (UniversalEnvelopingAlgebra.map K (LieSubalgebra.incl (borelSubalgebra H b)))

/-- `HasVermaFlag b M s` means that the `U(L)`-module `M` has a **Verma flag** with factors the
Verma modules `M(lam)` for `lam` in the multiset `s`, counted with multiplicity: a finite chain of
submodules from `0` to `M` whose successive quotients are isomorphic to these modules, in some order
(`Submodule.hasFiltrationFactors_iff_exists_chain`). -/
abbrev HasVermaFlag (M : Type*) [AddCommGroup M] [Module U M] (s : Multiset (Dual K H)) : Prop :=
  (⊤ : Submodule U M).HasFiltrationFactors (VermaModule b) s

section Induced

variable {E ι : Type*} [AddCommGroup E] [Module K E]
  [Module (_root_.UniversalEnvelopingAlgebra K (borelSubalgebra H b)) E]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (borelSubalgebra H b)) E]

variable {b}

/-- Let `E` have a basis of weight vectors `e i`, of weights `μ i`. If no basis vector has weight
`μ i + α`, then the elements of `𝔟` in the root space of `α` annihilate `e i`. -/
private theorem ι_smul_eq_zero_of_mem_rootSpace (e : Basis ι K E) {μ : ι → Dual K H}
    (he : ∀ i (x : borelSubalgebra H b) (hx : (x : L) ∈ H),
      UniversalEnvelopingAlgebra.ι K x • e i = μ i ⟨x, hx⟩ • e i)
    {i : ι} {α : H.root} (hα : ∀ j, μ j ≠ μ i + (IsKilling.rootSystem H).root α)
    {x : borelSubalgebra H b} (hx : (x : L) ∈ rootSpace H (α : H → K)) :
    UniversalEnvelopingAlgebra.ι K x • e i = 0 := by
  let f (h : H) : borelSubalgebra H b := ⟨h, le_borelSubalgebra H b h.property⟩
  have hf (i : ι) (h : H) : UniversalEnvelopingAlgebra.ι K (f h) • e i = μ i h • e i :=
    he i (f h) h.property
  -- `x • e i` has weight `μ i + α`, which is not the weight of any basis vector.
  have hw (h : H) : UniversalEnvelopingAlgebra.ι K (f h) • UniversalEnvelopingAlgebra.ι K x • e i =
      (μ i + (IsKilling.rootSystem H).root α) h • UniversalEnvelopingAlgebra.ι K x • e i := by
    have hbr : ⁅f h, x⁆ = (IsKilling.rootSystem H).root α h • x :=
      Subtype.ext (by simpa using IsKilling.lie_eq_smul_of_mem_rootSpace hx h)
    have hU := congrArg (UniversalEnvelopingAlgebra.ι K) hbr
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul, sub_eq_iff_eq_add] at hU
    rw [← mul_smul, hU]
    simp [-UniversalEnvelopingAlgebra.ι_apply, add_smul, mul_smul, hf, smul_comm _ (μ i h),
      add_comm]
  refine e.repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero]
  exact e.repr_eq_zero_of_weight_ne
    (f := fun h : H ↦ Algebra.lsmul K K E (UniversalEnvelopingAlgebra.ι K (f h)))
    (a := fun i h ↦ μ i h) hf hw fun hj ↦ hα j (LinearMap.ext (congrFun hj))

/-- Let `E` have a basis of weight vectors `e i`, of weights `μ i`. If no basis vector has weight
`μ i + α` for a positive root `α`, then `𝔟` acts on `e i` through its character of weight
`μ i`. -/
private theorem ι_smul_eq_borelCharacter_smul (e : Basis ι K E) {μ : ι → Dual K H}
    (he : ∀ i (x : borelSubalgebra H b) (hx : (x : L) ∈ H),
      UniversalEnvelopingAlgebra.ι K x • e i = μ i ⟨x, hx⟩ • e i)
    {i : ι} (hi : ∀ α ∈ posRoots (IsKilling.rootSystem H) b, ∀ j,
      μ j ≠ μ i + (IsKilling.rootSystem H).root α) (x : borelSubalgebra H b) :
    UniversalEnvelopingAlgebra.ι K x • e i = borelCharacter H b (μ i) x • e i := by
  obtain ⟨y, hy, n, hn, hyn⟩ :=
    Submodule.mem_sup.mp ((borelSubalgebra_toSubmodule H b).le x.property)
  -- The positive nilradical is the sum of the positive root spaces, and each of them kills `e i`.
  obtain ⟨hn', hn₀⟩ : ∃ hn : n ∈ borelSubalgebra H b,
      UniversalEnvelopingAlgebra.ι K (⟨n, hn⟩ : borelSubalgebra H b) • e i = 0 := by
    have hn' := (mem_positiveNilradical H b n).mp hn
    rw [rootSpaceSpan_eq_iSup] at hn'
    refine LieSubmodule.iSup_induction _ (motive := fun n ↦ ∃ hn : n ∈ borelSubalgebra H b,
      UniversalEnvelopingAlgebra.ι K (⟨n, hn⟩ : borelSubalgebra H b) • e i = 0) hn'
      (fun α z hz ↦ ?_) ?_ ?_
    · exact ⟨positiveNilradical_le_borelSubalgebra H b
        (mem_positiveNilradical_of_mem_rootSpace H b α.property hz),
        ι_smul_eq_zero_of_mem_rootSpace e he (hi α α.property) hz⟩
    · exact ⟨zero_mem _, by rw [← ZeroMemClass.zero_def, map_zero, zero_smul]⟩
    · rintro y z ⟨hy, hy₀⟩ ⟨hz, hz₀⟩
      exact ⟨add_mem hy hz, by
        rw [← AddMemClass.mk_add_mk _ _ _ hy hz, map_add]
        simp [-UniversalEnvelopingAlgebra.ι_apply, add_smul, hy₀, hz₀]⟩
  -- Both sides are additive in `x = y + n`, and they agree at `y ∈ H` and at `n`.
  have hy' : UniversalEnvelopingAlgebra.ι K (⟨y, le_borelSubalgebra H b hy⟩ : borelSubalgebra H b) •
      e i = borelCharacter H b (μ i) ⟨y, le_borelSubalgebra H b hy⟩ • e i := by
    rw [he i _ hy, borelCharacter_apply_of_mem_cartan H b _ hy]
  have hn₁ : UniversalEnvelopingAlgebra.ι K (⟨n, hn'⟩ : borelSubalgebra H b) • e i =
      borelCharacter H b (μ i) ⟨n, hn'⟩ • e i := by
    rw [hn₀, borelCharacter_apply_of_mem_positiveNilradical H b _ hn, zero_smul]
  rw [show x = ⟨y, le_borelSubalgebra H b hy⟩ + ⟨n, hn'⟩ from Subtype.ext hyn.symm]
  simp only [map_add, add_smul, hy', hn₁]

/-- **Induced modules have Verma flags.** Let `E` be a `U(𝔟)`-module with a finite basis of weight
vectors `e i`, of weights `μ i`. Then the induced module `U(L) ⊗_{U(𝔟)} E` has a Verma flag with
factors the Verma modules `M(μ i)`, one for each `i`. -/
theorem _root_.Module.Basis.hasVermaFlag_balancedExtension [Fintype ι] (e : Basis ι K E)
    {μ : ι → Dual K H} (he : ∀ i (x : borelSubalgebra H b) (hx : (x : L) ∈ H),
      UniversalEnvelopingAlgebra.ι K x • e i = μ i ⟨x, hx⟩ • e i) :
    HasVermaFlag b (BalancedExtension Φ E) (Finset.univ.val.map μ) := by
  classical
  induction hn : Fintype.card ι generalizing ι E with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    have : Subsingleton E := e.repr.toEquiv.subsingleton
    rw [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero]
    exact Submodule.hasFiltrationFactors_zero_iff.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i, hi⟩ := (IsKilling.rootSystem H).exists_forall_ne_add_root b μ
    -- The line through `e i` is a copy of the one-dimensional `𝔟`-module of weight `μ i`.
    let _ := (borelCharacter H b (μ i)).envelopingModule
    let φ := (borelCharacter H b (μ i)).toSpanSingleton (ι_smul_eq_borelCharacter_smul e he hi)
    have hφ : ⇑φ = LinearMap.toSpanSingleton K E (e i) :=
      funext fun a ↦ LieCharacter.toSpanSingleton_apply _ _ a
    have hφ' : Function.Injective φ := hφ ▸ smul_left_injective K (e.ne_zero i)
    have hexact := LinearMap.exact_map_mkQ_range φ
    have hspan : Submodule.span K (e '' {i}) = (LinearMap.range φ).restrictScalars K := by
      ext x
      rw [Set.image_singleton, Submodule.mem_span_singleton, Submodule.restrictScalars_mem,
        LinearMap.mem_range, hφ]
      simp only [LinearMap.toSpanSingleton_apply]
    -- The other basis vectors give a basis of weight vectors of the quotient.
    let e' : Basis {j // j ≠ i} K (E ⧸ LinearMap.range φ) :=
      ((e.quotientSpanImage {i}).map (Submodule.quotEquivOfEqRestrictScalars _ _ hspan)).reindex
        (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
    have he' (j : {j // j ≠ i}) : e' j = (LinearMap.range φ).mkQ (e j) := by
      rw [Basis.reindex_apply, Basis.map_apply, Basis.quotientSpanImage_apply,
        Submodule.quotEquivOfEqRestrictScalars_mk, Equiv.subtypeEquivRight_symm_apply_coe,
        Submodule.mkQ_apply]
    have hflag := ih e' (μ := fun j ↦ μ j) (fun j x hx ↦ by
      rw [he', ← map_smul, he j x hx]
      exact map_smul ((LinearMap.range φ).mkQ.restrictScalars K) _ _)
      ((Set.card_ne_eq i).trans (by rw [hn, Nat.add_sub_cancel]))
    have hline : HasVermaFlag b (BalancedExtension Φ K) {μ i} :=
      Submodule.hasFiltrationFactors_top_singleton_iff.mpr
        ⟨balancedExtensionEquivVermaModule b (μ i)⟩
    have hμ : Finset.univ.val.map μ = {μ i} + Finset.univ.val.map fun j : {j // j ≠ i} ↦ μ j := by
      rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Multiset.singleton_add,
        ← Finset.erase_val, ← Finset.filter_ne']
      exact congrArg _ (Finset.univ_val_map_subtype_restrict μ _).symm
    rw [hμ]
    exact hline.add_of_exact (BalancedExtension.map_injective_of_projective hφ')
      (BalancedExtension.map_surjective (LinearMap.range φ).mkQ_surjective)
      (BalancedExtension.map_exact_of_projective hexact) hflag

/-- **Multiplicities in the Verma flag of an induced module.** Let `E` be a finite-dimensional
`U(𝔟)`-module which is the sum of its weight spaces `E_χ` for `H`, where `H` acts on `E` through
`U(𝔟)`. Then `U(L) ⊗_{U(𝔟)} E` has a Verma flag in which each Verma module `M(χ)` occurs `dim E_χ`
times. -/
theorem exists_hasVermaFlag_balancedExtension [FiniteDimensional K E] [LieRingModule H E]
    [LieModule K H E] [DecidableEq (Dual K H)]
    (hH : ∀ (x : borelSubalgebra H b) (hx : (x : L) ∈ H) (m : E),
      UniversalEnvelopingAlgebra.ι K x • m = ⁅(⟨x, hx⟩ : H), m⁆)
    (hE : ⨆ χ : Dual K H, weightSpace E χ = ⊤) :
    ∃ s : Multiset (Dual K H), (∀ χ : Dual K H, s.count χ = finrank K (weightSpace E χ)) ∧
      HasVermaFlag b (BalancedExtension Φ E) s := by
  have hint : DirectSum.IsInternal fun χ : Dual K H ↦ (weightSpace E χ).toSubmodule := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
      (by rw [← LieSubmodule.iSup_toSubmodule, hE, LieSubmodule.top_toSubmodule])
    exact (LieSubmodule.iSupIndep_toSubmodule.mpr
      ((iSupIndep_genWeightSpace K H E).comp DFunLike.coe_injective)).mono
        fun χ ↦ weightSpace_le_genWeightSpace E χ
  let e := hint.collectedBasis fun χ ↦ finBasis K (weightSpace E χ)
  have := Module.Finite.finite_basis e
  let _ := Fintype.ofFinite (Σ χ : Dual K H, Fin (finrank K (weightSpace E χ)))
  refine ⟨Finset.univ.val.map Sigma.fst, fun χ ↦ ?_,
    e.hasVermaFlag_balancedExtension fun i x hx ↦ ?_⟩
  · simp_rw [Multiset.count_map, eq_comm (a := χ)]
    rw [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.sigmaSubtype χ), Fintype.card_fin]
  · rw [hH x hx]
    exact (mem_weightSpace _ _).mp (hint.collectedBasis_mem _ i) ⟨x, hx⟩

end Induced

/-! ### The generalized eigenspaces of the centre -/

section GeneralizedCharacter

open TauCeti.UniversalEnvelopingAlgebra

variable {b} {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module (_root_.UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K L) M]

/-- **A module with a Verma flag is the sum of the generalized eigenspaces of the centre.** It is
killed by the product of the kernels of the central characters `chi_lam` of the factors `M(lam)` of
its flag. -/
theorem HasVermaFlag.iSup_generalizedCharacter_eq_top {s : Multiset (Dual K H)}
    (h : HasVermaFlag b M s)
    (hcompat : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆) :
    ⨆ χ, generalizedCharacter K L M χ = ⊤ := by
  refine iSup_generalizedCharacter_eq_top_of_forall_mem_prod (s.map (vermaCentralCharacter b))
    fun z hz ↦ LinearMap.ext fun m ↦ ?_
  rw [Multiset.map_map] at hz
  rw [centralAction_apply, representation_apply_eq_smul hcompat, LinearMap.zero_apply,
    ← Subalgebra.smul_def]
  -- The centre acts on `M(lam)` through `chi_lam`.
  exact h.smul_eq_zero_of_mem_prod (fun lam _ ↦
    (VermaModule.hasInfinitesimalCharacter b lam).ker_le_annihilator (cyclicModule_ι_smul _)) hz
    Submodule.mem_top

/-- **The generalized eigenspaces of the centre inherit Verma flags.** Let `M` be a `U(L)`-module
whose action extends the Lie action of `L` on `M`, with a Verma flag with factors `M(lam)`,
`lam ∈ s`, and let `χ` be a character of the centre of `U(L)`. Then the generalized eigenspace
`M_χ` has a filtration by `U(L)`-submodules whose factors are the `M(lam)` with `chi_lam = χ`,
counted with multiplicity. Here `M_χ` is
`TauCeti.UniversalEnvelopingAlgebra.generalizedCharacter`, a `U(L)`-submodule of `M` through
`TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso`. -/
theorem HasVermaFlag.hasFiltrationFactors_generalizedCharacter {s : Multiset (Dual K H)}
    (h : HasVermaFlag b M s)
    (hcompat : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆)
    (χ : Subalgebra.center K U →ₐ[K] K)
    [DecidablePred fun lam : Dual K H ↦ vermaCentralCharacter b lam = χ] :
    (lieSubmoduleOrderIso hcompat (generalizedCharacter K L M χ)).HasFiltrationFactors
      (VermaModule b) (s.filter fun lam ↦ vermaCentralCharacter b lam = χ) := by
  -- The centre acts on `M(lam)` through `chi_lam`.
  have hker (lam : Dual K H) :
      RingHom.ker (vermaCentralCharacter b lam : Subalgebra.center K U →+* K) ≤
        Module.annihilator (Subalgebra.center K U) (VermaModule b lam) :=
    (VermaModule.hasInfinitesimalCharacter b lam).ker_le_annihilator (cyclicModule_ι_smul _)
  rw [← top_inf_eq (lieSubmoduleOrderIso hcompat _)]
  refine h.inf_primaryComponent (Z := Subalgebra.center K U)
    (q := RingHom.ker (χ : Subalgebra.center K U →+* K)) ?_ _ (fun lam _ hlam ↦ ⟨1, ?_⟩)
    fun lam _ hlam ↦ ?_
  · ext m
    rw [Submodule.restrictScalars_mem, mem_lieSubmoduleOrderIso,
      mem_generalizedCharacter_iff_mem_primaryComponent hcompat]
  · rw [pow_one, ← hlam]
    exact hker lam
  · -- The kernels of the distinct characters `χ` and `chi_lam` are coprime.
    exact Ideal.isCoprime_iff_codisjoint.mpr
      ((AlgHom.isCoprime_ker (Ne.symm hlam)).codisjoint.mono_right (hker lam))

/-- **The generalized eigenspaces of the centre inherit Verma flags**, for a flag indexed by a
finite type: if the factors of a Verma flag of `M` are the `M(μ i)`, one for each `i : ι`, then
`M_χ` has a filtration by `U(L)`-submodules whose factors are the `M(μ i)` with `chi_{μ i} = χ`, one
for each such `i`. -/
theorem HasVermaFlag.hasFiltrationFactors_generalizedCharacter_subtype {ι : Type*} [Fintype ι]
    {μ : ι → Dual K H} (h : HasVermaFlag b M (Finset.univ.val.map μ))
    (hcompat : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι K x • m = ⁅x, m⁆)
    (χ : Subalgebra.center K U →ₐ[K] K)
    [DecidablePred fun i ↦ vermaCentralCharacter b (μ i) = χ] :
    (lieSubmoduleOrderIso hcompat (generalizedCharacter K L M χ)).HasFiltrationFactors
      (VermaModule b)
      (Finset.univ.val.map fun i : {i // vermaCentralCharacter b (μ i) = χ} ↦ μ i) := by
  classical
  have h' := h.hasFiltrationFactors_generalizedCharacter hcompat χ
  rw [Multiset.filter_map, ← Finset.filter_val, ← Finset.univ_val_map_subtype_restrict] at h'
  -- The two sides agree up to decidability instances and unfolding `Subtype.restrict`.
  convert h' <;> rfl

end GeneralizedCharacter

end TauCeti
