/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.Topology.Algebra.Group.Strict
import TauCeti.Topology.Instances.NNReal

/-!
# The norm of the global Weil group

Let `L/K` be a finite Galois extension of number fields. The idele norm of `L` is invariant under
`Gal(L/K)`, and positive real numbers have unique positive `n`-th roots, so there is exactly one
homomorphism `‖·‖ : W_{L/K} → ℝ>0` whose value at `c ∈ C_L` is `|c|⁻¹`. It is continuous. This file
constructs it, together with its complex powers, the norm quasicharacters `w ↦ ‖w‖ ^ s` of
`W_{L/K}`.

The transfer `V : W_{L/K} → C_L` takes values in the classes fixed by `Gal(L/K)`, and
`‖w‖ ^ [L:K] = |V(w)|⁻¹`. If `V(w)` is the extension to `L` of a class `c` of `K`, then
`‖w‖ = |c|⁻¹`. In particular `‖w‖` is the absolute norm `N(v)` if `c` is the class of a uniformizer
at the finite place `v`.

The exponent `-1` agrees with the norm `weilAbsNorm` of the Weil group of a local field, which is
`|x|⁻¹` at the Artin symbol of `x`, for the Artin map that sends uniformizers to arithmetic
Frobenius elements. In the geometric normalization `c ∈ C_K` corresponds to elements `w` with
`V(w) = c⁻¹`, and for these `‖w‖ = |c|`.

The transition maps preserve the norm, so the norms of the groups `W_{L/K}` define a norm on the
global Weil group `W_K`. All these norms are proper maps: the elements of norm one form a compact
group.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `relativeGlobalWeilAbsNorm K L`: the norm `‖·‖ : W_{L/K} →* ℝ>0`.
* `continuousRelativeGlobalWeilAbsNorm K L`: the norm as a continuous homomorphism.
* `relativeGlobalWeilNormPow K L s`: the norm quasicharacter `‖·‖ ^ s : W_{L/K} →ₜ* ℂˣ`.
* `globalWeilAbsNorm K`, `globalWeilNormPow K s`: the norm and the norm quasicharacters of `W_K`.
* `continuousGlobalWeilAbsNorm K`: the norm of `W_K` as a continuous homomorphism.

## Main results

* `eq_relativeGlobalWeilAbsNorm_iff`: the norm is the only homomorphism to `ℝ>0` that is `|·|⁻¹` on
  `C_L`.
* `relativeGlobalWeilAbsNorm_of_transfer_eq`: `‖w‖ = |c|⁻¹` if the transfer of `w` is the extension
  of `c ∈ C_K`.
* `coe_relativeGlobalWeilNormPow_of_transfer_eq_ofAdicCompletion`: the value `N(v) ^ s` of the norm
  quasicharacter at an element whose transfer is a uniformizer at `v`.
* `relativeGlobalWeilAbsNorm_comp_eq`: homomorphisms `W_{M/F} → W_{L/K}` that are the idele class
  norm `C_M → C_L` preserve the norm.
* `relativeGlobalWeilAbsNorm_relativeGlobalWeilTransition`,
  `relativeGlobalWeilNormPow_relativeGlobalWeilTransition`: in particular the transition maps
  between the relative Weil groups of `K` preserve the norm and the norm quasicharacters.
* `relativeGlobalWeilAbsNorm_relativeGlobalWeilInclusion`,
  `relativeGlobalWeilNormPow_relativeGlobalWeilInclusion`: so do the inclusions
  `W_{L/E} → W_{L/K}` for intermediate fields `E`.
* `finite_range_relativeGlobalWeilNormPow_iff`, `finite_range_globalWeilNormPow_iff`: `‖·‖ ^ s` has
  finite image only for `s = 0`.
* `AlgHom.relativeGlobalWeilAbsNorm_globalWeilToRelative`: the norm of `w ∈ W_K` is the norm of its
  image in each `W_{L/K}`.
* `isProperMap_relativeGlobalWeilAbsNorm`, `isProperMap_globalWeilAbsNorm`: the norms are proper
  maps.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction NNReal

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-! ### The norm -/

private theorem existsUnique_relativeGlobalWeilAbsNorm :
    ∃! ν : RelativeGlobalWeilGroup K L →* ℝ≥0ˣ,
      ν.comp (relativeGlobalWeilExtension K L).inl = (ideleClassNorm (K := L))⁻¹ := by
  have hσ (σ : L ≃ₐ[K] L) (c : IdeleClassGroup (𝓞 L) L) :
      (ideleClassNorm (K := L))⁻¹ (σ • c) = (ideleClassNorm (K := L))⁻¹ c := by
    rw [inv_apply, inv_apply, ideleClassNorm_smul]
  -- The kernel is given explicitly, so that its commutative group structure is found first.
  exact GroupExtension.InducesAction.existsUnique_comp_inl_eq (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L)
    ⟨pow_left_injective Nat.card_pos.ne', IsRootableBy.surjective_pow ℝ≥0ˣ ℕ Nat.card_pos.ne'⟩ _ hσ

/-- **The norm of the relative global Weil group**, the homomorphism `‖·‖ : W_{L/K} → ℝ>0` whose
value at `c ∈ C_L` is the inverse `|c|⁻¹` of the idele class norm. -/
def relativeGlobalWeilAbsNorm : RelativeGlobalWeilGroup K L →* ℝ≥0ˣ :=
  (existsUnique_relativeGlobalWeilAbsNorm K L).choose

variable {K L}

/-- On `C_L` the norm is the inverse of the idele class norm. -/
@[simp]
theorem relativeGlobalWeilAbsNorm_inl (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilAbsNorm K L ((relativeGlobalWeilExtension K L).inl c) =
      (ideleClassNorm c)⁻¹ :=
  DFunLike.congr_fun (existsUnique_relativeGlobalWeilAbsNorm K L).choose_spec.1 c

/-- **Uniqueness of the norm**: it is the only homomorphism `W_{L/K} → ℝ>0` that is the inverse of
the idele class norm on `C_L`. -/
theorem eq_relativeGlobalWeilAbsNorm_iff {ν : RelativeGlobalWeilGroup K L →* ℝ≥0ˣ} :
    ν = relativeGlobalWeilAbsNorm K L ↔
      ∀ c, ν ((relativeGlobalWeilExtension K L).inl c) = (ideleClassNorm c)⁻¹ :=
  ⟨fun h c ↦ h ▸ relativeGlobalWeilAbsNorm_inl c, fun h ↦
    (existsUnique_relativeGlobalWeilAbsNorm K L).unique (MonoidHom.ext h)
      (MonoidHom.ext relativeGlobalWeilAbsNorm_inl)⟩

variable (K L) in
/-- The norm of the relative global Weil group is continuous. -/
@[fun_prop]
theorem continuous_relativeGlobalWeilAbsNorm : Continuous (relativeGlobalWeilAbsNorm K L) :=
  (continuous_relativeGlobalWeilGroup_iff _).2 <|
    (continuous_ideleClassNorm (K := L)).inv.congr fun c ↦ (relativeGlobalWeilAbsNorm_inl c).symm

variable (K L) in
/-- The norm of the relative global Weil group, as a continuous homomorphism. -/
def continuousRelativeGlobalWeilAbsNorm : RelativeGlobalWeilGroup K L →ₜ* ℝ≥0ˣ :=
  ⟨relativeGlobalWeilAbsNorm K L, continuous_relativeGlobalWeilAbsNorm K L⟩

/-- The bundled continuous norm takes the values of the norm. -/
@[simp]
theorem continuousRelativeGlobalWeilAbsNorm_apply (w : RelativeGlobalWeilGroup K L) :
    continuousRelativeGlobalWeilAbsNorm K L w = relativeGlobalWeilAbsNorm K L w :=
  (rfl)

/-- The `[L:K]`-th power of the norm of `w` is the inverse of the idele class norm of the transfer
of `w`. -/
theorem relativeGlobalWeilAbsNorm_pow_finrank (w : RelativeGlobalWeilGroup K L) :
    relativeGlobalWeilAbsNorm K L w ^ Module.finrank K L =
      (ideleClassNorm ((relativeGlobalWeilExtension K L).transfer w))⁻¹ := by
  rw [← IsGalois.card_aut_eq_finrank, ← relativeGlobalWeilAbsNorm_inl (K := K)]
  exact (GroupExtension.map_inl_transfer (M := IdeleClassGroup (𝓞 L) L)
    (relativeGlobalWeilExtension K L) (relativeGlobalWeilAbsNorm K L) w).symm

/-- An element has norm `1` exactly when its transfer is an idele class of norm `1`. -/
theorem relativeGlobalWeilAbsNorm_eq_one_iff {w : RelativeGlobalWeilGroup K L} :
    relativeGlobalWeilAbsNorm K L w = 1 ↔
      (relativeGlobalWeilExtension K L).transfer w ∈ IdeleClassGroup.normOne L := by
  rw [IdeleClassGroup.mem_normOne_iff, ← inv_eq_one (a := ideleClassNorm _),
    ← relativeGlobalWeilAbsNorm_pow_finrank, pow_eq_one_iff_left Module.finrank_pos.ne']

/-- **The norm through the transfer**: if the transfer of `w` is the extension to `L` of the idele
class `c` of `K`, then `w` has norm `|c|⁻¹`. -/
theorem relativeGlobalWeilAbsNorm_of_transfer_eq {w : RelativeGlobalWeilGroup K L}
    {c : IdeleClassGroup (𝓞 K) K}
    (h : (relativeGlobalWeilExtension K L).transfer w = ideleClassExtension K L c) :
    relativeGlobalWeilAbsNorm K L w = (ideleClassNorm c)⁻¹ := by
  refine pow_left_injective (Module.finrank_pos (R := K) (M := L)).ne' ?_
  simp only [relativeGlobalWeilAbsNorm_pow_finrank, h, ideleClassNorm_ideleClassExtension, inv_pow]

/-- If `w` has norm `|c|⁻¹` for the class `c` of a uniformizer at a finite place `v` of a number
field `F`, then `w` has norm `N(v)`. -/
private theorem coe_relativeGlobalWeilAbsNorm_of_eq_inv {F : Type*} [Field F] [NumberField F]
    {w : RelativeGlobalWeilGroup K L} (v : HeightOneSpectrum (𝓞 F)) {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1))
    (h : relativeGlobalWeilAbsNorm K L w =
      (ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v ϖ))⁻¹) :
    ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) = v.asIdeal.absNorm := by
  rw [h, IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk, Units.val_inv_eq_inv_val,
    NNReal.coe_inv, coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hϖ, inv_inv]

/-- **The norm at a uniformizer of `K`**: if the transfer of `w` is the extension to `L` of the
class of a uniformizer at the finite place `v` of `K`, then `w` has norm `N(v)`. -/
theorem coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion
    {w : RelativeGlobalWeilGroup K L} (v : HeightOneSpectrum (𝓞 K)) {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1))
    (h : (relativeGlobalWeilExtension K L).transfer w =
      ideleClassExtension K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)) :
    ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) = v.asIdeal.absNorm :=
  coe_relativeGlobalWeilAbsNorm_of_eq_inv v hϖ (relativeGlobalWeilAbsNorm_of_transfer_eq h)

/-- **The norm at a uniformizer of `L`**: the class in `C_L` of a uniformizer at the finite place
`u` of `L` has norm `N(u)` in `W_{L/K}`. -/
theorem coe_relativeGlobalWeilAbsNorm_inl_ofAdicCompletion (u : HeightOneSpectrum (𝓞 L))
    {ϖ : (u.adicCompletion L)ˣ} (hϖ : Valued.v (ϖ : u.adicCompletion L) = WithZero.exp (-1)) :
    ((relativeGlobalWeilAbsNorm K L ((relativeGlobalWeilExtension K L).inl
      (IdeleClassGroup.ofAdicCompletion (𝓞 L) L u ϖ)) : ℝ≥0) : ℝ) = u.asIdeal.absNorm :=
  coe_relativeGlobalWeilAbsNorm_of_eq_inv u hϖ (relativeGlobalWeilAbsNorm_inl _)

variable (K L) in
/-- **The norm `W_{L/K} → ℝ>0` is a proper map.** In particular its kernel is compact. -/
theorem isProperMap_relativeGlobalWeilAbsNorm : IsProperMap (relativeGlobalWeilAbsNorm K L) := by
  have := (relativeGlobalWeilExtension K L).finiteIndex_range_inl
  refine MonoidHom.isProperMap_of_comp_of_finiteIndex
    (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous
    (continuous_relativeGlobalWeilAbsNorm K L) ?_
  convert (Homeomorph.inv ℝ≥0ˣ).isProperMap.comp (isProperMap_ideleClassNorm (K := L)) using 1
  exact funext relativeGlobalWeilAbsNorm_inl

variable (K L) in
/-- The norm of the relative global Weil group is surjective, already on `C_L`. -/
theorem relativeGlobalWeilAbsNorm_surjective :
    Function.Surjective (relativeGlobalWeilAbsNorm K L) := fun t ↦
  let ⟨c, hc⟩ := ideleClassNorm_surjective (K := L) t⁻¹
  ⟨(relativeGlobalWeilExtension K L).inl c, by simp [hc]⟩

/-- **The norm in towers.** Let `L/K` and `M/F` be Galois extensions of number fields with
`L ⊆ M`. A homomorphism `W_{M/F} → W_{L/K}` that is the norm `C_M → C_L` on idele classes preserves
the norm. For `F = K` this applies to the transition map
(`relativeGlobalWeilAbsNorm_relativeGlobalWeilTransition`). -/
theorem relativeGlobalWeilAbsNorm_comp_eq {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] [Algebra L M]
    {φ : RelativeGlobalWeilGroup F M →* RelativeGlobalWeilGroup K L}
    (hφ : ∀ c, φ ((relativeGlobalWeilExtension F M).inl c) =
      (relativeGlobalWeilExtension K L).inl (ideleClassNormMap L M c)) :
    (relativeGlobalWeilAbsNorm K L).comp φ = relativeGlobalWeilAbsNorm F M :=
  eq_relativeGlobalWeilAbsNorm_iff.2 fun c ↦ by simp [hφ]

/-- **The transition maps** `W_{M/K} → W_{L/K}` **preserve the norm.** -/
@[simp]
theorem relativeGlobalWeilAbsNorm_relativeGlobalWeilTransition {M : Type} [Field M] [NumberField M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilAbsNorm K L (relativeGlobalWeilTransition K L M w) =
      relativeGlobalWeilAbsNorm K M w :=
  DFunLike.congr_fun (relativeGlobalWeilAbsNorm_comp_eq (K := K) (L := L)
    (φ := (relativeGlobalWeilTransition K L M : RelativeGlobalWeilGroup K M →* _))
    (relativeGlobalWeilTransition_inl K L M)) w

/-- **The inclusion** `W_{L/E} → W_{L/K}` of the relative Weil group of an intermediate field `E`
**preserves the norm.** -/
@[simp]
theorem relativeGlobalWeilAbsNorm_relativeGlobalWeilInclusion {E : Type} [Field E] [NumberField E]
    [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsGalois E L]
    (w : RelativeGlobalWeilGroup E L) :
    relativeGlobalWeilAbsNorm K L (relativeGlobalWeilInclusion K E L w) =
      relativeGlobalWeilAbsNorm E L w :=
  DFunLike.congr_fun ((eq_relativeGlobalWeilAbsNorm_iff
    (ν := (relativeGlobalWeilAbsNorm K L).comp
      (relativeGlobalWeilInclusion K E L : _ →* RelativeGlobalWeilGroup K L))).2 fun c ↦ by simp) w

/-- **The transition maps along embeddings** `L → M` **preserve the norm.** -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilAbsNorm_relativeGlobalWeilTransition {M : Type} [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (j : L →ₐ[K] M) (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilAbsNorm K L (j.relativeGlobalWeilTransition w) =
      relativeGlobalWeilAbsNorm K M w :=
  letI := j.toRingHom.toAlgebra
  DFunLike.congr_fun (relativeGlobalWeilAbsNorm_comp_eq (K := K) (L := L)
    (φ := (j.relativeGlobalWeilTransition : RelativeGlobalWeilGroup K M →* _))
    j.relativeGlobalWeilTransition_inl) w

/-! ### The norm quasicharacters -/

variable (K L) in
/-- **The norm quasicharacter** `w ↦ ‖w‖ ^ s` of the relative global Weil group, for a complex
exponent `s`. -/
def relativeGlobalWeilNormPow (s : ℂ) : RelativeGlobalWeilGroup K L →ₜ* ℂˣ :=
  (relativeGlobalWeilAbsNorm K L).cpowCharacter (continuous_relativeGlobalWeilAbsNorm K L) s

/-- The value of the norm quasicharacter with exponent `s` at `w` is `‖w‖ ^ s`. -/
@[simp]
theorem coe_relativeGlobalWeilNormPow_apply (s : ℂ) (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilNormPow K L s w : ℂ) =
      (((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ s _

/-- If `w` has norm `|c|⁻¹` for an idele class `c` of a number field `F`, then `‖w‖ ^ s` is the
value at `c` of the Hecke character `|·| ^ (-s)`. -/
private theorem relativeGlobalWeilNormPow_apply_of_eq_inv {F : Type*} [Field F] [NumberField F]
    (s : ℂ) {w : RelativeGlobalWeilGroup K L} {c : IdeleClassGroup (𝓞 F) F}
    (h : relativeGlobalWeilAbsNorm K L w = (ideleClassNorm c)⁻¹) :
    relativeGlobalWeilNormPow K L s w = HeckeCharacter.normPow F (-s) c := by
  refine Units.ext ?_
  rw [coe_relativeGlobalWeilNormPow_apply, HeckeCharacter.normPow_apply, h,
    Units.val_inv_eq_inv_val, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (coe_ideleClassNorm_pos c).le, Complex.cpow_neg]

/-- On `C_L` the norm quasicharacter `‖·‖ ^ s` is the Hecke character `|·| ^ (-s)` of `L`. -/
@[simp]
theorem relativeGlobalWeilNormPow_inl (s : ℂ) (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilNormPow K L s ((relativeGlobalWeilExtension K L).inl c) =
      HeckeCharacter.normPow L (-s) c :=
  relativeGlobalWeilNormPow_apply_of_eq_inv s (relativeGlobalWeilAbsNorm_inl c)

/-- **The norm quasicharacter corresponds to the norm character of `K`**: if the transfer of `w` is
the extension to `L` of the idele class `c` of `K`, then `‖w‖ ^ s` is the value at `c` of the Hecke
character `|·| ^ (-s)` of `K`. -/
theorem relativeGlobalWeilNormPow_of_transfer_eq (s : ℂ) {w : RelativeGlobalWeilGroup K L}
    {c : IdeleClassGroup (𝓞 K) K}
    (h : (relativeGlobalWeilExtension K L).transfer w = ideleClassExtension K L c) :
    relativeGlobalWeilNormPow K L s w = HeckeCharacter.normPow K (-s) c :=
  relativeGlobalWeilNormPow_apply_of_eq_inv s (relativeGlobalWeilAbsNorm_of_transfer_eq h)

/-- **The norm quasicharacter at a uniformizer**: if the transfer of `w` is the extension to `L` of
the class of a uniformizer at the finite place `v` of `K`, then `‖w‖ ^ s = N(v) ^ s`. -/
theorem coe_relativeGlobalWeilNormPow_of_transfer_eq_ofAdicCompletion (s : ℂ)
    {w : RelativeGlobalWeilGroup K L} (v : HeightOneSpectrum (𝓞 K)) {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1))
    (h : (relativeGlobalWeilExtension K L).transfer w =
      ideleClassExtension K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)) :
    (relativeGlobalWeilNormPow K L s w : ℂ) = (v.asIdeal.absNorm : ℂ) ^ s := by
  rw [coe_relativeGlobalWeilNormPow_apply,
    coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion v hϖ h, Complex.ofReal_natCast]

/-- The absolute value of `‖w‖ ^ s` is `‖w‖ ^ Re s`. -/
theorem norm_coe_relativeGlobalWeilNormPow_apply (s : ℂ) (w : RelativeGlobalWeilGroup K L) :
    ‖(relativeGlobalWeilNormPow K L s w : ℂ)‖ =
      ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s _

/-- **The transition maps** `W_{M/K} → W_{L/K}` **preserve the norm quasicharacters.** -/
@[simp]
theorem relativeGlobalWeilNormPow_relativeGlobalWeilTransition {M : Type} [Field M] [NumberField M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M] (s : ℂ)
    (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilNormPow K L s (relativeGlobalWeilTransition K L M w) =
      relativeGlobalWeilNormPow K M s w :=
  Units.ext <| by simp

/-- **The inclusion** `W_{L/E} → W_{L/K}` **preserves the norm quasicharacters.** -/
@[simp]
theorem relativeGlobalWeilNormPow_relativeGlobalWeilInclusion {E : Type} [Field E] [NumberField E]
    [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsGalois E L] (s : ℂ)
    (w : RelativeGlobalWeilGroup E L) :
    relativeGlobalWeilNormPow K L s (relativeGlobalWeilInclusion K E L w) =
      relativeGlobalWeilNormPow E L s w :=
  Units.ext <| by simp

/-- **The transition maps along embeddings** `L → M` **preserve the norm quasicharacters.** -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilNormPow_relativeGlobalWeilTransition {M : Type} [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (j : L →ₐ[K] M) (s : ℂ)
    (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilNormPow K L s (j.relativeGlobalWeilTransition w) =
      relativeGlobalWeilNormPow K M s w :=
  Units.ext <| by simp

variable (K L) in
/-- The norm quasicharacter with exponent `0` is trivial. -/
@[simp]
theorem relativeGlobalWeilNormPow_zero : relativeGlobalWeilNormPow K L 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

variable (K L) in
/-- Norm quasicharacters multiply by adding exponents. -/
@[simp]
theorem relativeGlobalWeilNormPow_add (s t : ℂ) :
    relativeGlobalWeilNormPow K L (s + t) =
      relativeGlobalWeilNormPow K L s * relativeGlobalWeilNormPow K L t :=
  MonoidHom.cpowCharacter_add _ _ s t

variable (K L) in
/-- The norm quasicharacter with the negated exponent is the inverse. -/
@[simp]
theorem relativeGlobalWeilNormPow_neg (s : ℂ) :
    relativeGlobalWeilNormPow K L (-s) = (relativeGlobalWeilNormPow K L s)⁻¹ :=
  MonoidHom.cpowCharacter_neg _ _ s

/-- **The norm quasicharacters do not have finite image**: `‖·‖ ^ s` has finite image only for
`s = 0`, when it is trivial. -/
theorem finite_range_relativeGlobalWeilNormPow_iff {s : ℂ} :
    (Set.range (relativeGlobalWeilNormPow K L s)).Finite ↔ s = 0 :=
  MonoidHom.finite_range_cpowCharacter_iff _ _ (relativeGlobalWeilAbsNorm_surjective K L)

/-! ### The norm of the global Weil group -/

variable (K) in
/-- **The norm of the global Weil group**, the homomorphism `‖·‖ : W_K → ℝ>0` that is the norm of
`W_{L/K}` on the image of `w` there, for every finite Galois extension `L/K`
(`AlgHom.relativeGlobalWeilAbsNorm_globalWeilToRelative`). -/
def globalWeilAbsNorm : GlobalWeilGroup K →* ℝ≥0ˣ :=
  (relativeGlobalWeilAbsNorm K K).comp
    ((Algebra.ofId K (SeparableClosure K)).globalWeilToRelative :
      GlobalWeilGroup K →* RelativeGlobalWeilGroup K K)

/-- **The maps `W_K → W_{L/K}` preserve the norm.** -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilAbsNorm_globalWeilToRelative
    (ι : L →ₐ[K] SeparableClosure K) (w : GlobalWeilGroup K) :
    relativeGlobalWeilAbsNorm K L (ι.globalWeilToRelative w) = globalWeilAbsNorm K w := by
  have h := (ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative
    (Algebra.ofId K L)).map_eq (relativeGlobalWeilAbsNorm K K) w
  have hι : ι.comp (Algebra.ofId K L) = Algebra.ofId K (SeparableClosure K) := Subsingleton.elim _ _
  rw [← AlgHom.relativeGlobalWeilAbsNorm_relativeGlobalWeilTransition (Algebra.ofId K L), h, hι,
    globalWeilAbsNorm, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

variable (K) in
/-- **The norm `W_K → ℝ>0` is a proper map.** In particular its kernel is compact. -/
theorem isProperMap_globalWeilAbsNorm : IsProperMap (globalWeilAbsNorm K) :=
  (isProperMap_relativeGlobalWeilAbsNorm K K).comp (AlgHom.isProperMap_globalWeilToRelative _)

variable (K) in
/-- The norm of the global Weil group is continuous. -/
@[fun_prop]
theorem continuous_globalWeilAbsNorm : Continuous (globalWeilAbsNorm K) :=
  (isProperMap_globalWeilAbsNorm K).continuous

variable (K) in
/-- The norm of the global Weil group, as a continuous homomorphism. -/
def continuousGlobalWeilAbsNorm : GlobalWeilGroup K →ₜ* ℝ≥0ˣ :=
  ⟨globalWeilAbsNorm K, continuous_globalWeilAbsNorm K⟩

/-- The bundled continuous norm of the global Weil group takes the values of the norm. -/
@[simp]
theorem continuousGlobalWeilAbsNorm_apply (w : GlobalWeilGroup K) :
    continuousGlobalWeilAbsNorm K w = globalWeilAbsNorm K w :=
  (rfl)

variable (K) in
/-- The norm of the global Weil group is an open quotient map; in particular it is surjective. -/
theorem isOpenQuotientMap_globalWeilAbsNorm : IsOpenQuotientMap (globalWeilAbsNorm K) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    (isProperMap_globalWeilAbsNorm K).isClosedMap.isQuotientMap (continuous_globalWeilAbsNorm K) <|
      (relativeGlobalWeilAbsNorm_surjective K K).comp
        (AlgHom.isOpenQuotientMap_globalWeilToRelative _).surjective

variable (K) in
/-- **The norm quasicharacter** `w ↦ ‖w‖ ^ s` of the global Weil group, for a complex exponent
`s`. -/
def globalWeilNormPow (s : ℂ) : GlobalWeilGroup K →ₜ* ℂˣ :=
  (globalWeilAbsNorm K).cpowCharacter (continuous_globalWeilAbsNorm K) s

/-- The value of the norm quasicharacter with exponent `s` at `w` is `‖w‖ ^ s`. -/
@[simp]
theorem coe_globalWeilNormPow_apply (s : ℂ) (w : GlobalWeilGroup K) :
    (globalWeilNormPow K s w : ℂ) = (((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ s _

/-- The absolute value of `‖w‖ ^ s` is `‖w‖ ^ Re s`. -/
theorem norm_coe_globalWeilNormPow_apply (s : ℂ) (w : GlobalWeilGroup K) :
    ‖(globalWeilNormPow K s w : ℂ)‖ = ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s _

/-- **The maps `W_K → W_{L/K}` preserve the norm quasicharacters.** -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilNormPow_globalWeilToRelative
    (ι : L →ₐ[K] SeparableClosure K) (s : ℂ) (w : GlobalWeilGroup K) :
    relativeGlobalWeilNormPow K L s (ι.globalWeilToRelative w) = globalWeilNormPow K s w :=
  Units.ext <| by simp

variable (K) in
/-- The norm quasicharacter with exponent `0` is trivial. -/
@[simp]
theorem globalWeilNormPow_zero : globalWeilNormPow K 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

variable (K) in
/-- Norm quasicharacters multiply by adding exponents. -/
@[simp]
theorem globalWeilNormPow_add (s t : ℂ) :
    globalWeilNormPow K (s + t) = globalWeilNormPow K s * globalWeilNormPow K t :=
  MonoidHom.cpowCharacter_add _ _ s t

variable (K) in
/-- The norm quasicharacter with the negated exponent is the inverse. -/
@[simp]
theorem globalWeilNormPow_neg (s : ℂ) : globalWeilNormPow K (-s) = (globalWeilNormPow K s)⁻¹ :=
  MonoidHom.cpowCharacter_neg _ _ s

/-- **The norm quasicharacters of `W_K` do not have finite image**: `‖·‖ ^ s` has finite image only
for `s = 0`, when it is trivial. -/
theorem finite_range_globalWeilNormPow_iff {s : ℂ} :
    (Set.range (globalWeilNormPow K s)).Finite ↔ s = 0 :=
  MonoidHom.finite_range_cpowCharacter_iff _ _ (isOpenQuotientMap_globalWeilAbsNorm K).surjective

end TauCeti.ClassFieldTheory
